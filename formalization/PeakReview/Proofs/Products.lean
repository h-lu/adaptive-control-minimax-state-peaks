module

public import PeakReview.Proofs.Gram

/-! Bounds from a quadratic budget on the increments of a scalar recursion. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {a : ℝ}

theorem b_eq (a : ℝ) (k : ℕ) : bTerm a k = (a / Real.sqrt k)^k := by
  unfold bTerm
  split
  · subst k; rw [pow_zero]
  rfl

theorem b_nonneg (ha : 0 ≤ a) (k : ℕ) : 0 ≤ bTerm a k := by
  rw [b_eq];positivity

theorem b_sq (a : ℝ) (k : ℕ) : bTerm a k ^ 2 = (a^2 / k)^k := by
  rw [b_eq,←pow_mul,mul_comm k,pow_mul,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem b_geometric (ha : 0 ≤ a) (k : ℕ) : bTerm a k ≤ Real.exp (a^2) * (1/2 : ℝ)^k := by
  by_cases hk : k = 0
  · subst k
    simpa [bTerm] using Real.one_le_exp_iff.mpr (sq_nonneg a)
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let x := a / Real.sqrt k
  have he : (k:ℝ) * x^2 = a^2 := by
    unfold x
    rw [div_pow,Real.sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']
  have hx : x ≤ Real.exp (x^2) * (1/2) := by
    linarith [sq_nonneg (x - 1),Real.add_one_le_exp (x^2)]
  rw [b_eq,←he,Real.exp_nat_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) hx _

theorem b_summable (ha : 0 ≤ a) : Summable (bTerm a) :=
  Summable.of_nonneg_of_le (b_nonneg ha) (b_geometric ha)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)

theorem b_sum (ha : 0 ≤ a) : ∑' k, bTerm a k ≤ 2 * Real.exp (a^2) := by
  apply ((b_summable ha).tsum_le_tsum (b_geometric ha)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)).trans
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  exact le_of_eq (by ring)

namespace Energy

variable {r S : ℕ → ℝ}

theorem distinct_prod (ha : 0 ≤ a)
    (he : ∀ T, ∑ t ∈ Finset.range T, r t ^ 2 ≤ a^2) {j t : ℕ} (hj : j ≤ t) :
    ∏ i ∈ Finset.range j, r (t-1-i) ≤ bTerm a j := by
  by_cases hz : j = 0
  · simp [hz,bTerm]
  have hp : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hi : ∑ i ∈ Finset.range j, (r (t-1-i))^2 ≤ a^2 := by
    apply le_trans _ (he t)
    refine Finset.sum_le_sum_of_injOn (fun i => t-1-i) ?_ ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
    · intro i hi l hl e
      simp only [Finset.mem_coe,Finset.mem_range] at hi hl
      dsimp at e
      omega
    · intro b hb
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_range.mpr (by omega)
  apply le_of_sq_le_sq _ (b_nonneg ha _)
  rw [b_sq,← Finset.prod_pow]
  simpa using prod_le_of_sum_le (Finset.range j) (fun i => (r (t-1-i))^2)
    (div_nonneg (sq_nonneg a) hp.le) (fun _ _ => sq_nonneg _)
    (by rw [Finset.card_range,mul_div_cancel₀ _ hp.ne'];exact hi)

theorem iterated (h0 : S 0 = 0) (hr : ∀ t, 0 ≤ r t)
    (hs : ∀ t, S (t+1) ≤ 1 + r t * S t) (t : ℕ) :
    S t ≤ ∑ j ∈ Finset.range t, ∏ i ∈ Finset.range j, r (t-1-i) := by
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel,Finset.range_zero,Finset.prod_empty]
    rw [add_comm _ (1:ℝ)]
    refine (hs t).trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left ih (hr _)).trans_eq ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_range_succ',Nat.sub_zero,mul_comm]
    exact congrArg (· * r t) (Finset.prod_congr rfl fun i _ =>
      congrArg r (show t-1-i = t-(i+1) by omega))

theorem infinite_bound (ha : 0 ≤ a) (h0 : S 0 = 0) (hr : ∀ t, 0 ≤ r t)
    (he : ∀ T, ∑ t ∈ Finset.range T, r t ^ 2 ≤ a^2)
    (hs : ∀ t, S (t+1) ≤ 1 + r t * S t) (t : ℕ) : S t ≤ ∑' j, bTerm a j :=
  (iterated h0 hr hs t).trans ((Finset.sum_le_sum fun _ hj =>
    distinct_prod ha he (Finset.mem_range.mp hj).le).trans
    ((b_summable ha).sum_le_tsum _ (fun j _ => b_nonneg ha j)))

