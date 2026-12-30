module

public import PeakReview.Proofs.ResponseRange

/-! Upper response bound from a surviving pair and the opposite endpoint. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Passive

variable {a b h m e f A B C F J X Y Z U W R M L T : ℝ}

open Reflect

variable {z p u d q v : Point} {μ ν : ℝ}

theorem half_dot (p u z : Point) : half p u ⬝ᵥ z = (p ⬝ᵥ z - u ⬝ᵥ z)/2 := by
  rw [half,smul_dotProduct,smul_eq_mul,sub_dotProduct]
  ring

theorem decrease (h : Reflect.Trial p d u z X μ)
    (hu : |2*μ-u ⬝ᵥ z| ≤ width z) :
    X ≤ 1+(p ⬝ᵥ z + width z)/2 - |d ⬝ᵥ z| - max (|d ⬝ᵥ z|/2) |half p u ⬝ᵥ z| := by
  have hc := h.center (-(outwardUnit (d ⬝ᵥ z))) (by simp)
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,neg_mul,outward_mul] at hc
  have h₁ := (abs_le.mp hc).1
  have h₂ := (abs_le.mp hu).1
  have h₃ : X+μ-p ⬝ᵥ z + |d ⬝ᵥ z| ≤ 1 := (add_le_add_left (le_abs_self _) _).trans h.pair
  have h₄ := (abs_le.mp h.res).2
  rw [half_dot,le_sub_iff_add_le,add_comm,←le_sub_iff_add_le,max_le_iff,abs_le]
  refine ⟨by linarith,?_,?_⟩ <;> linarith

theorem row_bounds (h : Reflect.Trial p d u z X μ) (i : Fin 2) :
    |p i|+|d i| ≤ 1 ∧ |half p u i| ≤ 1-|d i|/2 ∧ 2*half p u i-1 ≤ p i := by
  have hb : |p i|+|d i| ≤ 1 := abs_pair.mp ⟨h.plus i,h.minus i⟩
  refine ⟨hb,?_,?_⟩
  · simp only [half,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [abs_sub (p i) (u i),h.last i]
  simp only [half,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  linarith [(abs_le.mp (h.last i)).1]

theorem other_bounds (h : Second q v z Y ν) :
    half q v ∈ box 2 1 ∧ |half q v ⬝ᵥ z| ≤ 1 := by
  constructor
  · intro i
    simp only [half,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [abs_sub (q i) (v i),h.left i,h.right i]
  rw [half_dot,abs_le]
  constructor <;> linarith [(abs_le.mp h.res).1,(abs_le.mp h.res).2,
    (abs_le.mp h.res').1,(abs_le.mp h.res').2]

theorem reg_limits (h : Reflect.Trial p d u z X μ) :
    |d ⬝ᵥ z| ≤ 1 ∧ |half p u ⬝ᵥ z| ≤ 1-|d ⬝ᵥ z|/2 := by
  have ht := h.pair
  rw [half_dot,abs_le (a := (p ⬝ᵥ z-u ⬝ᵥ z)/2)]
  have h₁ := le_abs_self (X+μ-p ⬝ᵥ z)
  have h₂ := neg_le_abs (X+μ-p ⬝ᵥ z)
  exact ⟨by linarith [abs_nonneg (X+μ-p ⬝ᵥ z)],by linarith [(abs_le.mp h.res).1],
    by linarith [(abs_le.mp h.res).2]⟩

theorem regular_cap {p t : ℝ} (hp : |p|+|a| ≤ 1) :
    (p*t+|t|)/2 ≤ (1-a/2)* |t| := by
  have h := mul_le_mul_of_nonneg_right (show |p| ≤ 1-a by linarith [le_abs_self a]) (abs_nonneg t)
  linarith [le_abs_self (p*t),abs_mul p t]

theorem negative_cap {p t : ℝ} (hp : 2*h-1 ≤ p) (ht : t < 0) :
    (p*t+|t|)/2 ≤ (1-h)* |t| := by
  rw [abs_of_neg ht]
  linarith [mul_le_mul_of_nonpos_right hp ht.le]

