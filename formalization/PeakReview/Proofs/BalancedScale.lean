module

public import PeakReview.Proofs.BalancedChoice

/-! Restoring the coordinate scales in the balanced section. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Balanced

variable {K C P G H X Y t B : ℝ} {d p Z V : Vec 4}

variable {T w : Vec 4} {ρ : ℝ}

structure Diagonal (s T : Vec 4) (ρ r q : ℝ) : Prop where
  pos : 0 < ρ
  lower : 0 < r
  entry : ∀ i, r ≤ T i ∧ T i ≤ 1
  rest : ∀ i, i ≠ 0 → ρ ≤ T i
  uniform : ∃ a : ℝ, T*s = a • (1 : Vec 4)
  bound : target q ≤ ρ^2 * (4*(T 0*(total s+q))+2*(q*q)) + q*q*q*(2*r)

theorem Diagonal.positive (h : Diagonal s T ρ r q) (i) : 0 < T i :=
  h.lower.trans_le (h.entry i).1

theorem shift_dot (T p z : Vec 4) : (T*p) ⬝ᵥ z = p ⬝ᵥ (T*z) := by
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply];ring

theorem Diagonal.to_flat (h : Diagonal s T ρ r q) (hp : p ∈ flat 1) : T*p ∈ flat s := by
  refine ⟨?_,?_⟩
  · intro i
    rw [Pi.mul_apply,abs_mul,abs_of_pos (h.positive i)]
    exact (mul_le_of_le_one_right (h.positive i).le (hp.1 i)).trans (h.entry i).2
  obtain ⟨a,ha⟩ := h.uniform
  rw [shift_dot,ha,dotProduct_smul,hp.2,smul_zero]

theorem Diagonal.mass_lower (h : Diagonal s T ρ r q) (hm : 2 ≤ mass d) :
    2*r ≤ mass (T*d) := by
  refine (mul_le_mul_of_nonneg_right hm h.lower.le).trans ?_
  rw [mass,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [Pi.mul_apply,abs_mul,abs_of_pos (h.positive i),mul_comm]
    exact mul_le_mul_of_nonneg_right (h.entry i).1 (abs_nonneg _)

def scaled (T : Vec 4) (ρ : ℝ) (w : Vec 4) : Vec 4 := fun i => ρ/T i*w i

theorem Diagonal.shrink (h : Diagonal s T ρ r q) (hi : i ≠ 0) (w : Vec 4) :
    |scaled T ρ w i| ≤ |w i| := by
  rw [scaled,abs_mul,abs_of_pos (div_pos h.pos (h.positive i))]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (h.positive i)).mpr (h.rest i hi))

theorem Diagonal.eval (h : Diagonal s T ρ r q) (u w p : Vec 4) :
    (T*p) ⬝ᵥ (u+scaled T ρ w) = ρ * (p ⬝ᵥ (ρ⁻¹ • (T*u) + w)) := by
  have he : T * (u+scaled T ρ w) = ρ • (ρ⁻¹ • (T*u)+w) := by
    rw [smul_add,smul_inv_smul₀ h.pos.ne']
    ext i
    rw [Pi.mul_apply,Pi.add_apply,mul_add]
    simp only [Pi.add_apply,Pi.mul_apply,scaled,Pi.smul_apply,smul_eq_mul]
    rw [←mul_assoc,mul_div_cancel₀ _ (h.positive i).ne']
  rw [shift_dot,he,dotProduct_smul,smul_eq_mul]

theorem Diagonal.population (h : Diagonal s T ρ r q) (hg : Gaps (T*z) G K C)
    (hw : w ∈ box 4 (K+q*q)) (h0 : w 0 = 0) :
    populated (cut (deck s 0) z (scaled T ρ w) (q*q)) := by
  intro i
  by_cases hi : i = 0
  · subst i
    exact ⟨0,deck_zero ..,by simp [scaled,h0,mul_self_nonneg]⟩
  rw [cut,deck,ite_eq_right hi]
  have hp : T*e₁ ∈ flat s := h.to_flat (six_in _ (by simp [six]))
  have he : (T*e₁) ⬝ᵥ z = K := (shift_dot ..).trans hg.max_row
  have hk := hg.pos.trans_le (hg.low.trans hg.le)
  exact answer (p := T*e₁) (fun _ => flat_scale hp) (hk.trans_eq he.symm).ne'
    (mul_self_nonneg _) (by rw [he,abs_of_pos hk];exact (h.shrink hi w).trans (hw i))

theorem Diagonal.keep (h : Diagonal s T ρ r q) (hg : Gaps (T*z) G K C)
    (hi : i ≠ 0) (hw : |w i| ≤ C+q*q) (hp : p ∈ W (T*z)) :
    T*p ∈ halfDiff (cut (deck s 0) z (scaled T ρ w) (q*q) i) := by
  obtain ⟨a,ha,ha'⟩ := trim_radius ((h.shrink hi w).trans hw)
    (hg.pos.trans_le hg.low).le (mul_self_nonneg _)
  obtain ⟨f,hf,g,hg',he⟩ := hg.keep ha hp
  rw [cut,deck,ite_eq_right hi]
  refine ⟨_,⟨h.to_flat hf.1,?_⟩,_,⟨h.to_flat hg'.1,?_⟩,?_⟩
  · rwa [shift_dot,hf.2]
  · rwa [shift_dot,hg'.2]
  ext j
  simp only [he,Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

