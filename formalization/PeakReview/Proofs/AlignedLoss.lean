module

public import PeakReview.Proofs.SecondSupport

/-! Transferring a signed pair of outputs to the same orthant. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

variable {X Y M N u' w' : ℝ}

theorem signs_match (hx : 0 < |X|) (hy : 0 < |Y|) (hp : 0 ≤ X*Y*M*N) :
    outwardUnit X*outwardUnit Y* |M| * |N| = M*N := by
  apply mul_left_cancel₀ (mul_ne_zero (abs_pos.mp hx) (abs_pos.mp hy))
  rw [←mul_assoc (X*Y) M N,abs_of_nonneg hp |>.symm,abs_mul,abs_mul,abs_mul]
  rw [←show outwardUnit X*X = |X| from outward_mul _,
    ←show outwardUnit Y*Y = |Y| from outward_mul _]
  ring

theorem signed_components (hx : 0 < |X|) (hy : 0 < |Y|) (hp : 0 ≤ X*Y*M*N)
    (u w : ℝ) :
    let A := outwardUnit X*u
    let B := outwardUnit Y*w
    |A| = |u| ∧ |B| = |w| ∧ A* |X|+B* |Y|=u*X+w*Y ∧
    abs (A* |M|+B* |N|) = |u*M+w*N| := by
  dsimp only
  have h₁ (x : ℝ) : outwardUnit x* |x| = x := by
    rw [←outward_mul,←mul_assoc,coord_square (outward_abs x),one_mul]
  refine ⟨by simp [abs_mul],by simp [abs_mul],?_,?_⟩
  · rw [mul_comm _ u,mul_comm _ w,mul_assoc,mul_assoc w,h₁,h₁]
  apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs,sq_abs,add_sq,add_sq,mul_pow,mul_pow,sq_abs,mul_pow,mul_pow,sq_abs,
    ←sq_abs (outwardUnit X),←sq_abs (outwardUnit Y),outward_abs,outward_abs]
  linear_combination 2*u*w*signs_match hx hy hp

theorem Data.aligned (h : Data p) (hs : 1 < p.s) (hv : 0 < p.v)
    (hp : 0 ≤ p.z p.i*p.z p.j*firstM p*secondN p)
    (hq : 0 ≤ q) (hm : q*p.m ≤ p.s) (hn : q*p.nMag ≤ p.v) :
    q*(2*p.f*p.m+p.s-2-p.v) ≤ 2*slack p := by
  obtain ⟨u,w,hu,hw,he,hp'⟩ := h.attained (h.step hs)
  let A := outwardUnit (p.z p.i)*u
  let B := outwardUnit (p.z p.j)*w
  obtain ⟨ha,hb,h₁,h₂⟩ :=
    signed_components (show 0 < p.s by linarith) hv hp u w
  have he' : |A*p.s+B*p.v| = p.r := (congrArg abs h₁).trans he
  have hp'' : |A*p.m+B*p.nMag| ≤ 1+p.v+(1-p.H)*p.m+(1-p.G)*p.nMag := h₂.trans_le hp'
  have h₃ : |A*(p.s-q*p.m)+B*(p.v-q*p.nMag)| ≤
      p.s-q*p.m+(p.v-q*p.nMag) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul A,abs_mul B,abs_of_nonneg (sub_nonneg.mpr hm),abs_of_nonneg (sub_nonneg.mpr hn)]
    exact add_le_add (mul_le_of_le_one_left (sub_nonneg.mpr hm) (ha.trans_le (hu.trans h.H01.2)))
      (mul_le_of_le_one_left (sub_nonneg.mpr hn) (hb.trans_le (hw.trans h.G01.2)))
  have h₄ : p.r ≤ p.s-q*p.m+(p.v-q*p.nMag)+q*(1+p.v+(1-p.H)*p.m+(1-p.G)*p.nMag) := by
    rw [←he',show A*p.s+B*p.v = A*(p.s-q*p.m)+B*(p.v-q*p.nMag)+q*(A*p.m+B*p.nMag) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hq]
    exact add_le_add h₃ (mul_le_mul_of_nonneg_left hp'' hq)
  linarith only [h₄,mul_le_mul_of_nonneg_left h.before.1 hq,mul_le_mul_of_nonneg_left h.Lsum hq,
    h.loss,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.H01.2),
    mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h.G01.2),
    show slack p=p.s+p.v-p.r from rfl]

