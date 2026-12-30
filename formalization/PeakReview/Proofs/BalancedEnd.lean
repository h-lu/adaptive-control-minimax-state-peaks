module

public import PeakReview.Proofs.BalancedScale

/-! The balanced lower bound after returning to the original row coordinates. -/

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

theorem Diagonal.balanced_middle (h : Diagonal s T ρ r q)
    (hg : Gaps (T*z) (T 0*(total s+q)) K C) (hq : 0 < q) : middle q s z 0 := by
  intro u
  let V := ρ⁻¹ • (T*u)
  obtain ⟨w,hw,h0,d,hd,hm,ho,p,hp,hfree⟩ := hg.scores V hq
  apply respond (scaled T ρ w)
  have hf := h.population hg hw h0
  have ho' : (T*d) ⬝ᵥ (u+scaled T ρ w) = 0 := by rw [h.eval,ho,mul_zero]
  have hl : |(T*p) ⬝ᵥ (u+scaled T ρ w)| = ρ*|p ⬝ᵥ (V+w)| := by
    rw [h.eval,abs_mul,abs_of_pos h.pos]
  have hb (j) (hj : j ≠ 0) : ρ*|d j| ≤ |(T*d) j| := by
    rw [Pi.mul_apply,abs_mul,abs_of_pos (h.positive j)]
    exact mul_le_mul_of_nonneg_right (h.rest j hj) (abs_nonneg _)
  have ht {m n : ℝ} (he : 4*(T 0*(total s+q))+2*(q*q) ≤ m*|p ⬝ᵥ (V+w)|)
      (hn : ρ*m ≤ n) : target q ≤ n * |(T*p) ⬝ᵥ (u+scaled T ρ w)| + q*q*q*mass (T*d) := by
    apply h.bound.trans
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (h.mass_lower hm) (by positivity))
    apply (mul_le_mul_of_nonneg_left he (sq_nonneg ρ)).trans
    rw [show ρ^2 * (m * |p ⬝ᵥ (V+w)|) = ρ*m * (ρ * |p ⬝ᵥ (V+w)|) by ring,←hl]
    exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)
  rcases hfree with ⟨i,j,hi,hj,hij,hwi,hwj,he⟩|⟨hw',i,j,hi,hj,hij,he⟩
  · exact last_one (by positivity) hf (h.keep hg hi hwi hd) ho' hij
      (h.keep hg hj hwj hp) (ht he (hb _ hj))
  obtain ⟨l,hl'⟩ := Attack.outside (r := ![(0 : Fin 4),i,j]) (by decide : 3 < 4)
  have h0l : (0 : Fin 4) ≠ l := hl' 0
  have hil : i ≠ l := hl' 1
  have hjl : j ≠ l := hl' 2
  exact last_double (by positivity) hf (h.keep hg h0l.symm (hw' _) hd) ho'
    hil.symm hjl.symm hij (h.keep hg hi (hw' _) hp) (h.keep hg hj (hw' _) hp)
    (ht he (by rw [mul_add];exact add_le_add (hb _ hi) (hb _ hj)))

