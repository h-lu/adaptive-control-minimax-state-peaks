module

public import PeakReview.Proofs.Path

/-! Compact convex posteriors and exact realization of finite and infinite histories. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ} {F G : Rows n} {A : Plant n} {w : Noise n} {x y : Vec n} {K : Policy n}

theorem norm_iff {r : ℝ} (hr : 0 ≤ r) : ‖x‖ ≤ r ↔ ∀ i, |x i| ≤ r := by
  simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (x := x) hr)

theorem abs_coord (x : Vec n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

theorem box_eq (n : ℕ) (hD : 0 ≤ D) : box n D = Metric.closedBall 0 D := by
  ext a
  rw [Metric.mem_closedBall, dist_zero_right, norm_iff hD]
  rfl

theorem prior_good (n : ℕ) (hD : 0 ≤ D) : good D (prior n D) := by
  intro i
  unfold prior
  rw [box_eq n hD]
  exact ⟨⟨0, Metric.mem_closedBall_self hD⟩, isCompact_closedBall .., convex_closedBall ..,
    Set.Subset.rfl⟩

theorem pop_of_good (hf : good D F) : populated F := fun i => (hf i).1
theorem pop_of_fits (ha : fits F A) : populated F := fun i => ⟨A i, ha i⟩
theorem exists_fits (hf : populated F) : ∃ A, fits F A := by
  choose a ha using hf
  exact ⟨Matrix.of a, ha⟩

theorem fits_zero (n : ℕ) (hD : 0 ≤ D) : fits (prior n D) 0 := by
  intro i j
  simpa using hD

theorem legal_zero (n : ℕ) : legal (0 : Noise n) := by
  intro j
  simp

theorem strip_convex (x : Vec n) (c r : ℝ) :
    Convex ℝ {a : Vec n | |a ⬝ᵥ x - c| ≤ r} := by
  intro a ha b hb s t hs ht hst
  change |a ⬝ᵥ x - c| ≤ r at ha
  change |b ⬝ᵥ x - c| ≤ r at hb
  change |(s • a + t • b) ⬝ᵥ x - c| ≤ r
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  rw [show s * (a ⬝ᵥ x) + t * (b ⬝ᵥ x) - c =
      s * (a ⬝ᵥ x - c) + t * (b ⬝ᵥ x - c) by linear_combination c * hst]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha hs)
    (mul_le_mul_of_nonneg_left hb ht)).trans_eq (by rw [← add_mul, hst, one_mul])

theorem strip_closed (x : Vec n) (c r : ℝ) :
    IsClosed {a : Vec n | |a ⬝ᵥ x - c| ≤ r} :=
  isClosed_le ((continuous_id.dotProduct continuous_const).sub continuous_const).abs
    continuous_const

theorem update_good (hf : good D F) (hp : populated (update F x y)) :
    good D (update F x y) := by
  intro i
  exact ⟨hp i, (hf i).2.1.inter_right (strip_closed x (y i) 1),
    (hf i).2.2.1.inter (strip_convex x (y i) 1), fun _ ha => (hf i).2.2.2 ha.1⟩

theorem posterior_good (hf : good D F) {o : List (Observation n)}
    (hp : populated (posterior F o)) : good D (posterior F o) := by
  induction o generalizing F with
  | nil => rwa [show posterior F [] = F by ext i a; simp [posterior]]
  | cons r o ih =>
    have e : posterior F (r :: o) = posterior (update F r.regressor r.residual) o := by
      ext i a
      simp only [posterior, update, Set.mem_ofPred_eq, List.mem_cons, or_imp, forall_and,
        forall_eq, and_assoc]
    rw [e] at hp ⊢
    apply ih _ hp
    apply update_good hf
    intro i
    obtain ⟨a, ha, _⟩ := hp i
    exact ⟨a, ha⟩

theorem rows_good (hf : good D F) {h : List (Vec n)}
    (hp : populated (rowsAt F K h)) : good D (rowsAt F K h) :=
  posterior_good hf hp

theorem fits_update : fits (update F x y) A ↔ fits F A ∧ ‖y - A *ᵥ x‖ ≤ 1 := by
  rw [norm_iff zero_le_one]
  change (∀ i, A i ∈ F i ∧ |A i ⬝ᵥ x - y i| ≤ 1) ↔
    (∀ i, A i ∈ F i) ∧ ∀ i, |y i - A i ⬝ᵥ x| ≤ 1
  simp only [forall_and, abs_sub_comm (y _) (_ ⬝ᵥ x)]

theorem obs_iff : y ∈ observations F x ↔ ∃ (A : Plant n) (z : Vec n),
    fits F A ∧ ‖z‖ ≤ 1 ∧ y = A *ᵥ x + z := by
  constructor
  · intro hy
    obtain ⟨A, ha⟩ := exists_fits (F := update F x y) hy
    exact ⟨A, _, (fits_update.mp ha).1, (fits_update.mp ha).2, by abel⟩
  · rintro ⟨A, z, ha, hz, rfl⟩
    exact pop_of_fits (F := update F x (A *ᵥ x + z)) (A := A)
      (fits_update.mpr ⟨ha, by simpa using hz⟩)

theorem fits_path (K : Policy n) (x : Vec n) (ha : fits F A) (hw : legal w) (t : ℕ) :
    fits (rowsAt F K (path K A w x t)) A := by
  induction t with
  | zero => rwa [path, rows_singleton]
  | succ t ih =>
    rw [path, rows_snoc _ _ (path_ne K A w x t), fits_update]
    exact ⟨ih, by rw [show ∀ u v : Vec n, u + v + w t - v - u = w t by intros; abel]; exact hw t⟩

theorem good_path (K : Policy n) (x : Vec n) (hf : good D F) (ha : fits F A)
    (hw : legal w) (t : ℕ) : good D (rowsAt F K (path K A w x t)) :=
  rows_good hf (pop_of_fits (fits_path K x ha hw t))

theorem fits_replay {h : List (Vec n)} (hx : h.head? = some x)
    (ha : fits (rowsAt F K h) A) :
    fits F A ∧ ∃ w : Noise n, legal w ∧ path K A w x (h.length - 1) = h ∧
      ∀ j, h.length - 1 ≤ j → w j = 0 := by
  induction h using List.reverseRecOn with
  | nil => contradiction
  | append_singleton h z ih =>
    by_cases hn : h = []
    · subst h
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hx
      subst z
      rw [List.nil_append, rows_singleton] at ha
      exact ⟨ha, 0, legal_zero n, rfl, fun _ _ => rfl⟩
    rw [List.head?_append_of_ne_nil _ hn] at hx
    rw [rows_snoc K F hn, fits_update] at ha
    obtain ⟨hf, w, hw, he, _⟩ := ih hx ha.1
    let e := z - K h - A *ᵥ lastState h
    let v : Noise n := fun j => if j < h.length - 1 then w j else
      if j = h.length - 1 then e else 0
    have hl := List.length_pos_iff.mpr hn
    have hv : legal v := by
      intro j
      dsimp [v]
      split
      · exact hw _
      split
      · exact ha.2
      simp
    refine ⟨hf, v, hv, ?_, ?_⟩
    · rw [show (h ++ [z]).length - 1 = h.length - 1 + 1 by simp; omega, path,
        ← path_noise_congr K A w x (h.length-1) (v := v) (by intro j hj; simp [v, hj]), he]
      simp only [v, lt_self_iff_false, ↓reduceIte, e]
      congr 2
      abel
    · intro j hj
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hj
      simp [v, show ¬ j < h.length - 1 by omega, show j ≠ h.length - 1 by omega]

theorem histories : Claim.histories := by
  intro n _ D _ F hf x K h hx
  have hn : h ≠ [] := by rintro rfl; contradiction
  refine ⟨⟨?_, ?_⟩, fun A => ⟨?_, ?_⟩, rows_good hf, rows_snoc K F hn⟩
  · intro hp
    obtain ⟨A, ha⟩ := exists_fits hp
    obtain ⟨hA, w, hw, he, ht⟩ := fits_replay hx ha
    exact ⟨A, w, hA, hw, he, ht⟩
  · rintro ⟨A, w, ha, hw, he, _⟩
    exact pop_of_fits (he ▸ fits_path K x ha hw (h.length-1) : fits (rowsAt F K h) A)
  · intro ha
    obtain ⟨hA, w, hw, he, _⟩ := fits_replay hx ha
    exact ⟨hA, w, hw, he⟩
  · rintro ⟨ha, w, hw, he⟩
    exact he ▸ fits_path K x ha hw (h.length-1)

theorem onePlant : Claim.onePlant := by
  intro n _ D _ F hf x K v hx
  constructor
  · intro hp
    let G := fun t => rowsAt F K (segment v t)
    have gs (t : ℕ) : G (t+1) = update (G t) (v t) (v (t+1) - K (segment v t)) := by
      unfold G
      rw [segment_succ, rows_snoc _ _ (segment_ne t v), segment_last]
    have hc (i : Fin n) (t : ℕ) : IsCompact (G t i) :=
      (rows_good hf (hp t) i).2.1
    have hm (i : Fin n) (t : ℕ) : G (t+1) i ⊆ G t i := by
      rw [gs]
      exact fun _ h => h.1
    choose a ha using fun i => IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun t => G t i) (hm i) (fun t => hp t i) (hc i 0) (fun t => (hc i t).isClosed)
    let A := Matrix.of a
    have hA (t : ℕ) : fits (G t) A := fun i => Set.mem_iInter.mp (ha i) t
    let w : Noise n := fun t => v (t+1) - K (segment v t) - A *ᵥ v t
    refine ⟨A, w, ?_, ?_, ?_⟩
    · have h0 : fits (rowsAt F K [v 0]) A := hA 0
      rwa [rows_singleton] at h0
    · intro t
      have ht := hA (t+1)
      rw [gs, fits_update] at ht
      exact ht.2
    · intro t
      induction t with
      | zero => rw [← hx]; rfl
      | succ t ih =>
        rw [path, ih, segment_succ, segment_last]
        dsimp only [w]
        congr 2
        abel
  · rintro ⟨A, w, ha, hw, he⟩ t
    rw [← he t]
    exact pop_of_fits (fits_path K x ha hw t)

