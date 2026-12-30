module

public import PeakReview.Proofs.EnergyWindow

/-! From slab constraints on increments to finite and infinite product estimates. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Energy

variable {a : ℝ} {M : ℕ → Plant n} {z : ℕ → Vec n}

structure System (z : ℕ → Vec n) (M : ℕ → Plant n) (a : ℝ) : Prop where
  init : z 0 = 0
  total : ∀ T, ∑ i ∈ Finset.range T, sqFrob (M i) ≤ a^2
  step : ∀ i, eu (z (i+1) - M i *ᵥ z i) ≤ 1
  past : ∀ i, ∀ j < i, eu (M i *ᵥ z j) ≤ 2

theorem System.inf (h : System z M a) (ha : 0 ≤ a) (t : ℕ) : eu (z t) ≤ ∑' k, bTerm a k := by
  apply infinite_bound (S := fun t => eu (z t)) (r := fun t => Real.sqrt (sqFrob (M t)))
    ha (by simp [h.init]) (fun _ => Real.sqrt_nonneg _) ?_ ?_ t
  · intro T
    simpa only [Real.sq_sqrt (frob_nonneg _)] using h.total T
  intro i
  have hu := eu_add (z (i+1) - M i *ᵥ z i) (M i *ᵥ z i)
  rw [sub_add_cancel] at hu
  exact hu.trans (add_le_add (h.step _) (eu_mulVec _ _))

theorem unit_dual (x : Vec n) :
    ∃ u : Vec n, eu u ≤ 1 ∧ (u = 0 ∧ eu x ≤ 1 ∨ u ⬝ᵥ x = max 1 (eu x)) := by
  rcases le_or_gt (eu x) 1 with h|h
  · exact ⟨0,by simp,.inl ⟨rfl,h⟩⟩
  have hp := zero_lt_one.trans h
  refine ⟨(eu x)⁻¹ • x,?_,.inr ?_⟩
  · rw [eu_smul,abs_inv,abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  rw [smul_dotProduct,smul_eq_mul,eu_dot,max_eq_right h.le,sq,inv_mul_cancel_left₀ hp.ne']

theorem System.witness (h : System z M a) (i : ℕ) :
    ∃ d : Vec n, eu d^2 ≤ sqFrob (M i) ∧ |Q z (i+1) - d ⬝ᵥ z i| ≤ 1 ∧
      ∀ j < i, |d ⬝ᵥ z j| ≤ 2 := by
  obtain ⟨u,hu,he⟩ := unit_dual (z (i+1))
  refine ⟨u ᵥ* M i,?_,?_,?_⟩
  · have hb := (eu_vecMul (M i) u).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hu)
    exact (pow_le_pow_left₀ (eu_nonneg _) hb 2).trans_eq (Real.sq_sqrt (frob_nonneg _))
  · rw [← dotProduct_mulVec,Q]
    rcases he with ⟨rfl,he⟩|he
    · simp [he]
    rw [←he,←dotProduct_sub]
    exact (eu_cauchy _ _).trans ((mul_le_of_le_one_left (eu_nonneg _) hu).trans (h.step i))
  · intro j hj
    rw [← dotProduct_mulVec]
    exact (eu_cauchy _ _).trans ((mul_le_of_le_one_left (eu_nonneg _) hu).trans (h.past i j hj))

theorem System.finite (h : System z M a) (hn : 1 ≤ n) (ha : 0 ≤ a) (t : ℕ) :
    eu (z t) ≤ budget n a := by
  choose d hd using h.witness
  apply Estimates.bound (d := d) _ hn ha h.init t
  exact ⟨fun T => (Finset.sum_le_sum (fun i _ => (hd i).1)).trans (h.total T),
    fun i => (hd i).2.1,fun i => (hd i).2.2⟩

