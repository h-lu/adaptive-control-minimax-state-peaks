module

public import PeakReview.Proofs.Fire

/-! Weighted estimate in the adverse direction, even for very small new radii. -/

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

theorem Active.back_high (h : Active p) (ha : 3/5 ≤ p.a) :
    p.a*back p+p.b*p.V ≤ 7/2 := by
  have hv : p.b*p.V-p.a*max 0 (p.b*p.v-p.a*p.s) ≤ 53/100*p.a*p.s := by
    have ht : 53/100*(p.b*p.v-p.a*p.s) ≤ p.a*max 0 (p.b*p.v-p.a*p.s) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 53/100)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (le_max_left _ _))
    linarith only [ht,mul_le_mul_of_nonneg_left h.other.2 h.d.b0]
  linarith only [h.range_test.2 p.a ⟨h.d.a0,h.d.a1⟩,
    mul_le_mul_of_nonneg_left h.backward h.d.a0,mul_le_mul_of_nonneg_left h.qtop h.d.a0,hv]

theorem U_eq (h : Data p) : p.U = |p.after p.i/p.D| := by
  rw [Trial.U,abs_div,abs_of_pos h.pos]

theorem Active.back_low (h : Active p) (ha : p.a ≤ 3/5) :
    p.a*back p+p.b*p.V ≤ 7/2 := by
  have hc : back p ≤ p.U+1/5 := by
    have ht : -θ p*(p.after p.i/p.D) ≤ p.U := (le_abs_self _).trans (by
      rw [abs_mul,abs_neg,direction_unit,one_mul,U_eq h.d])
    exact add_le_add ht le_rfl
  have hb : back p ≤ 203/250+14/3+1/5-2*(p.b*p.v) := by
    linarith only [hc,h.d.clip,h.qtop,h.d.safe,h.d.top,le_max_right (p.a*p.s) (p.b*p.v)]
  rcases le_or_gt p.V (2*p.a*p.v) with hv|hv
  · linarith only [mul_le_mul_of_nonneg_left hb h.d.a0,mul_le_mul_of_nonneg_left hv h.d.b0,ha]
  have hp := h.tall.1
  have ha' : p.a < 53/200 := by
    apply lt_of_mul_lt_mul_right _ (v0 p)
    linarith only [hv,h.other.2]
  linarith only [mul_le_mul_of_nonneg_left hb h.d.a0,ha',
    mul_nonneg h.d.a0 (mul_nonneg h.d.b0 (v0 p)),
    mul_le_mul_of_nonneg_left h.other.1 h.d.b0,h.d.b1]

theorem Active.back_weight (h : Active p) : p.a*back p+p.b*p.V ≤ 2+2/p.D := by
  have he := (le_total p.a (3/5)).elim h.back_low h.back_high
  rw [show (2:ℝ)/p.D=2*(1/p.D) by ring]
  linarith only [he,h.d.quarter]

theorem Active.forward (h : Active p) :
    θ p*(p.after p.i/p.D)-1/5 ≤ p.U-1/5 := by
  have ht : θ p*(p.after p.i/p.D) ≤ p.U := (le_abs_self _).trans (by
    rw [abs_mul,direction_unit,one_mul,U_eq h.d])
  exact sub_le_sub ht le_rfl

theorem adjusted_j (p : Trial) : adjusted p p.j = p.after p.j := by
  simp [adjusted,axis,Trial.j]

theorem Active.adjusted_i (h : Active p) :
    |adjusted p p.i|/p.D = θ p*(p.after p.i/p.D)-1/5 ∨ |adjusted p p.i|/p.D = back p := by
  have he : |adjusted p p.i|/p.D = |θ p*(p.after p.i/p.D)-1/5| := by
    have hx : adjusted p p.i = p.after p.i-p.D*θ p/5 := by
      simp [adjusted,axis,shift,θ,Trial.j]
    rw [hx,←abs_of_pos h.d.pos,←abs_div,abs_of_pos h.d.pos]
    have hz : θ p*((p.after p.i-p.D*θ p/5)/p.D)=θ p*(p.after p.i/p.D)-1/5 := by
      have hd := h.d.pos
      field_simp
      linarith only [congrArg (fun x => p.D*x) (coord_square (direction_unit p))]
    rw [←hz,abs_mul,direction_unit,one_mul]
  rw [he]
  rcases le_total 0 (θ p*(p.after p.i/p.D)-1/5) with hp|hp
  · exact .inl (abs_of_nonneg hp)
  right;rw [abs_of_nonpos hp,back];ring

