module

public import PeakReview.Proofs.Rows

/-! Actual midpoint actions and exact row-pair extrema. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ} {F : Rows n} {A : Plant n} {w : Noise n} {S : Set (Vec n)}

theorem fits_drop {o : List (Observation n)} (ha : fits (posterior F o) A) (k : ℕ) :
    fits (posterior F (o.drop k)) A :=
  fun i => ⟨(ha i).1, fun r hr => (ha i).2 r (List.mem_of_mem_drop hr)⟩

theorem functional_eq {h : List (Vec n)}
    (hp : populated (rowsAt (prior n D) (functional n D) h)) :
    functional n D h = predict (rowsAt (prior n D) (functional n D) h) (lastState h) := by
  unfold functional
  rw [compile]
  exact ite_eq_left hp

theorem coefficient_eq {h : List (Vec n)}
    (hp : populated (rowsAt (prior n D) (coefficient n D) h)) :
    coefficient n D h = coefficients (rowsAt (prior n D) (coefficient n D) h) (lastState h) := by
  unfold coefficient
  rw [compile]
  exact ite_eq_left hp

theorem midpointActions : Claim.midpointActions := by
  intro n _ D hD A w ha hw t
  let K := recent n D
  let h := path K A w 0 t
  have hr := fits_drop (o := past K h) (fits_path K 0 ha hw t) (t - n)
  refine ⟨fun K => ⟨good_path K 0 (prior_good n hD) ha hw t, fits_path K 0 ha hw t⟩,
    functional_eq (pop_of_fits (fits_path _ 0 ha hw t)),
    coefficient_eq (pop_of_fits (fits_path _ 0 ha hw t)),
    posterior_good (prior_good n hD) (pop_of_fits hr), hr, ?_⟩
  have he : (past K h).length = t := by simp [past, h]
  change recent n D h = predict (posterior _ ((past K h).drop (t - n))) (lastState h)
  conv => lhs; unfold recent; rw [compile]
  rw [← he] at hr ⊢
  exact ite_eq_left (pop_of_fits hr)

theorem eval_compact (hs : IsCompact S) (x : Vec n) : IsCompact (evals S x) :=
  hs.image (continuous_id.dotProduct continuous_const)

theorem eval_ne (hs : S.Nonempty) (x : Vec n) : (evals S x).Nonempty := hs.image _

theorem eval_mem {a : Vec n} (ha : a ∈ S) (x : Vec n) : a ⬝ᵥ x ∈ evals S x :=
  ⟨a, ha, rfl⟩

theorem eval_bounds (hs : IsCompact S) {a : Vec n} (ha : a ∈ S) (x : Vec n) :
    sInf (evals S x) ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ sSup (evals S x) :=
  ⟨csInf_le (eval_compact hs x).bddBelow (eval_mem ha x),
   le_csSup (eval_compact hs x).bddAbove (eval_mem ha x)⟩

theorem mid_bound (hs : IsCompact S) {a : Vec n} (ha : a ∈ S) (x : Vec n) :
    |a ⬝ᵥ x - mid (evals S x)| ≤ rad (evals S x) := by
  obtain ⟨h₁, h₂⟩ := eval_bounds hs ha x
  unfold rad mid
  rw [abs_le]
  constructor <;> linarith

theorem eval_interval (hn : S.Nonempty) (hs : IsCompact S) (hc : Convex ℝ S) (x : Vec n) :
    evals S x = Set.Icc (sInf (evals S x)) (sSup (evals S x)) := by
  let f : Vec n →ₗ[ℝ] ℝ :=
    ⟨⟨fun a => a ⬝ᵥ x, fun a b => add_dotProduct a b x⟩,
      fun c a => smul_dotProduct c a x⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact eval_bounds hs ha x
  exact (hc.linear_image f).ordConnected.out
    ((eval_compact hs x).sInf_mem (eval_ne hn x))
    ((eval_compact hs x).sSup_mem (eval_ne hn x))

theorem rad_greatest (hn : S.Nonempty) (hs : IsCompact S) (x : Vec n) :
    IsGreatest {v : ℝ | ∃ m d : Vec n, m+d ∈ S ∧ m-d ∈ S ∧ v = |d ⬝ᵥ x|}
      (rad (evals S x)) := by
  constructor
  · have ht := eval_compact hs x
    obtain ⟨a, ha, ea⟩ := ht.sSup_mem (eval_ne hn x)
    obtain ⟨b, hb, eb⟩ := ht.sInf_mem (eval_ne hn x)
    refine ⟨(2:ℝ)⁻¹ • (a+b), (2:ℝ)⁻¹ • (a-b), ?_, ?_, ?_⟩
    · rw [show (2:ℝ)⁻¹ • (a+b) + (2:ℝ)⁻¹ • (a-b) = a by ext; simp; ring]
      exact ha
    · rw [show (2:ℝ)⁻¹ • (a+b) - (2:ℝ)⁻¹ • (a-b) = b by ext; simp; ring]
      exact hb
    · change a ⬝ᵥ x = _ at ea
      change b ⬝ᵥ x = _ at eb
      unfold rad
      rw [smul_dotProduct, smul_eq_mul, sub_dotProduct, ea, eb,
        abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
          (csInf_le ht.bddBelow (ht.sSup_mem (eval_ne hn x)))))]
      ring
  · rintro _ ⟨m, d, hp, hm, rfl⟩
    have hb := eval_bounds hs hp x
    have he := eval_bounds hs hm x
    rw [add_dotProduct] at hb
    rw [sub_dotProduct] at he
    unfold rad
    rw [abs_le]
    constructor <;> linarith

theorem abs_pair {a b r : ℝ} :
    |a + b| ≤ r ∧ |a - b| ≤ r ↔ |a| + |b| ≤ r := by
  rw [abs_le, abs_le, abs_eq_max_neg, abs_eq_max_neg, ← max_add_add_right,
    max_le_iff, ← max_add_add_left, ← max_add_add_left, max_le_iff, max_le_iff]
  constructor <;> intro h <;> constructor <;> constructor <;> linarith

theorem pair_iff (D : ℝ) (o : List (Observation n)) (i : Fin n) (m d : Vec n) :
    (m+d ∈ posterior (prior n D) o i ∧ m-d ∈ posterior (prior n D) o i) ↔
      (∀ j, |m j| + |d j| ≤ D) ∧
      ∀ r ∈ o, |r.residual i - m ⬝ᵥ r.regressor| + |d ⬝ᵥ r.regressor| ≤ 1 := by
  have obs (r : Observation n) :
      |(m+d) ⬝ᵥ r.regressor - r.residual i| ≤ 1 ∧
      |(m-d) ⬝ᵥ r.regressor - r.residual i| ≤ 1 ↔
      |r.residual i - m ⬝ᵥ r.regressor| + |d ⬝ᵥ r.regressor| ≤ 1 := by
    rw [add_dotProduct, sub_dotProduct, abs_sub_comm (r.residual i), ← abs_pair,
      add_sub_right_comm, sub_right_comm]
  constructor
  · rintro ⟨⟨hp, hp'⟩, hm, hm'⟩
    exact ⟨fun j => abs_pair.mp ⟨hp j, hm j⟩,
      fun r hr => (obs r).mp ⟨hp' r hr, hm' r hr⟩⟩
  · rintro ⟨hb, ho⟩
    exact ⟨⟨fun j => (abs_pair.mpr (hb j)).1, fun r hr => ((obs r).mpr (ho r hr)).1⟩,
      fun j => (abs_pair.mpr (hb j)).2, fun r hr => ((obs r).mpr (ho r hr)).2⟩

theorem pair : Claim.pair := by
  intro n _ D hD o F hp i x
  obtain ⟨hn, hs, hc, _⟩ := posterior_good (prior_good n hD) hp i
  exact ⟨pair_iff D o i, eval_interval hn hs hc x, rad_greatest hn hs x⟩

