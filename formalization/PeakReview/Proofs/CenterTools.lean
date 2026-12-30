module

public import PeakReview.Proofs.PlaneTools

/-! Exact extrema and the initial centering commands on the untouched prior. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D R a b : ℝ} {F : Rows n} {x y z : Vec n} {S : Set (Vec n)}
  {K : Policy n} {A : Plant n} {w : Noise n} {t : ℕ}

theorem endpoints (h : ∀ p ∈ S, a ≤ p ⬝ᵥ x ∧ p ⬝ᵥ x ≤ b)
    (hl : ∃ p ∈ S, p ⬝ᵥ x = a) (hu : ∃ p ∈ S, p ⬝ᵥ x = b) :
    sInf (evals S x) = a ∧ sSup (evals S x) = b := by
  have h₁ : IsLeast (evals S x) a := ⟨hl,by rintro _ ⟨p,hp,rfl⟩;exact (h p hp).1⟩
  have h₂ : IsGreatest (evals S x) b := ⟨hu,by rintro _ ⟨p,hp,rfl⟩;exact (h p hp).2⟩
  exact ⟨h₁.csInf_eq,h₂.csSup_eq⟩

theorem mid_eq (h : ∀ p ∈ S, a ≤ p ⬝ᵥ x ∧ p ⬝ᵥ x ≤ b)
    (hl : ∃ p ∈ S, p ⬝ᵥ x = a) (hu : ∃ p ∈ S, p ⬝ᵥ x = b) :
    mid (evals S x) = (b+a)/2 := by
  obtain ⟨hl',hu'⟩ := endpoints h hl hu
  rw [mid,hl',hu']

theorem symmetric_mid (hn : S.Nonempty) (hc : IsCompact S)
    (hs : ∀ p ∈ S, -p ∈ S) (x : Vec n) : mid (evals S x) = 0 := by
  obtain ⟨p,hp,he⟩ := (eval_compact hc x).sSup_mem (eval_ne hn x)
  change p ⬝ᵥ x = _ at he
  obtain ⟨q,hq,he'⟩ := (eval_compact hc x).sInf_mem (eval_ne hn x)
  change q ⬝ᵥ x = _ at he'
  have hb := (eval_bounds hc (hs p hp) x).1
  have hb' := (eval_bounds hc (hs q hq) x).2
  rw [neg_dotProduct,he] at hb
  rw [neg_dotProduct,he'] at hb'
  unfold mid
  linarith

theorem prior_mid (hD : 0 ≤ D) (x : Vec n) : mid (evals (box n D) x) = 0 := by
  have hs : IsCompact (box n D) := by rw [box_eq _ hD];exact isCompact_closedBall _ _
  exact symmetric_mid ⟨0,fun j => by simpa⟩ hs
    (fun p hp i => by rw [Pi.neg_apply,abs_neg];exact hp i) x

theorem prior_predict (hD : 0 ≤ D) (x : Vec n) : predict (prior n D) x = 0 := by
  ext i
  simp [predict,prior,prior_mid hD]

theorem prior_center (n : ℕ) (hD : 0 ≤ D) : center (box n D) = 0 := by
  ext i
  exact prior_mid hD _

theorem prior_coefficients (hD : 0 ≤ D) (x : Vec n) : coefficients (prior n D) x = 0 := by
  ext i
  simp [coefficients,prior,prior_center _ hD]

theorem rows_zero (K : Policy n) (F : Rows n) (x : Vec n) : rowsAt F K [x] = F := by
  ext i p
  simp [rowsAt,past,posterior]

theorem functional_zero (n : ℕ) (hD : 0 ≤ D) : functional n D [0] = 0 := by
  rw [functional_eq,rows_zero,prior_predict hD]
  rw [rows_zero];exact pop_of_good (prior_good _ hD)

theorem functional_first (hD : 0 ≤ D) (hx : ‖x‖ ≤ 1) : functional n D [0,x] = 0 := by
  have he := Plane.first_rows (K := functional n D) (F := prior n D)
    (x := x) (by rwa [functional_zero _ hD,sub_zero])
  rw [functional_eq,he,prior_predict hD]
  rw [he];exact pop_of_good (prior_good _ hD)

theorem predict_le (hg : good D F) (ha : fits F A) (hw : ‖z‖ ≤ 1)
    (hR : 0 ≤ R) (h : ∀ i, rad (evals (F i) x) ≤ R-1) :
    ‖A *ᵥ x + predict F x + z‖ ≤ R := by
  rw [norm_iff hR]
  intro i
  change |A i ⬝ᵥ x + -mid (evals (F i) x) + z i| ≤ R
  apply (abs_add_le _ _).trans
  rw [←sub_eq_add_neg]
  linarith [mid_bound (hg i).2.1 (ha i) x,h i,(norm_iff zero_le_one).mp hw i]

theorem functional_step (ha : fits (prior n D) A) (hw : legal w) (t : ℕ) :
    let K := functional n D
    state K A w 0 (t+1) =
      A *ᵥ state K A w 0 t + predict (info D K A w t) (state K A w 0 t) + w t := by
  dsimp only
  rw [state_succ,functional_eq (pop_of_fits (fits_path _ 0 ha hw t))]
  rfl

