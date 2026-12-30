module

public import PeakReview.Proofs.FireSigns

/-! The corrected state and the invariant to be maintained from the next action. -/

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

variable {B C : Rows 2}

structure Maintained (D : ℝ) (B : Rows 2) (x : Point) (i : Fin 2) : Prop where
  norm : ‖x‖ ≤ P D
  other_mag : |x (other i)| ≤ 13/4
  safe : weight D B x i ≤ 2+2*D
  transverse : widths D B i (other i) ≤ 553/750
  thin : ∀ k, widths D B (other i) k ≤ 4/25

theorem unscale {s v : ℝ} (hd : 0 < D) (hh : a*(s/D)+b*(v/D) ≤ 2+2/D) :
    a*s+b*v ≤ 2+2*D := by
  rw [←mul_div_assoc,←mul_div_assoc,←add_div,div_le_iff₀ hd] at hh
  linarith only [hh,div_mul_cancel₀ (2:ℝ) hd.ne']

theorem Active.weight (h : Active p) (he : p.excess ≤ p.a/5) :
    Coeff.weight p.D (p.F (p.t+1)) (adjusted p) p.i ≤ 2+2*p.D := by
  change p.a* |adjusted p p.i|+p.b* |adjusted p p.j| ≤ _
  rw [adjusted_j]
  apply unscale h.d.pos
  change p.a*(|adjusted p p.i|/p.D)+p.b*p.V ≤ _
  rcases h.adjusted_i with hx|hx
  · rw [hx]
    unfold Trial.excess at he
    linarith only [he,mul_le_mul_of_nonneg_left h.forward h.d.a0]
  rw [hx];exact h.back_weight

theorem Active.norm (h : Active p) : ‖adjusted p‖ ≤ P p.D := by
  have hc : ‖p.after‖ ≤ P p.D := h.d.prefix.norm le_rfl
  rw [norm_iff (P_pos h.d.pos.le).le]
  intro j
  rcases cases p.i j with rfl|rfl
  · have hy := (div_le_div_of_nonneg_right ((abs_coord _ p.i).trans hc) h.d.pos.le)
    change p.U ≤ P p.D/p.D at hy
    rw [←div_le_div_iff_of_pos_right h.d.pos]
    rcases h.adjusted_i with hx|hx
    · rw [hx];linarith only [h.forward,hy]
    rw [hx]
    apply h.back_cap.trans
    rw [le_div_iff₀ h.d.pos,P]
    linarith only [div_mul_cancel₀ (1:ℝ) h.d.pos.ne']
  change |adjusted p p.j| ≤ _
  rw [adjusted_j];exact (abs_coord _ _).trans hc

theorem Active.initial (h : Active p) (he : p.excess ≤ p.a/5) :
    Maintained p.D (p.F (p.t+1)) (adjusted p) p.i := by
  refine ⟨h.norm,?_,h.weight he,h.bound_b,?_⟩
  · change |adjusted p p.j| ≤ _
    rw [adjusted_j]
    linarith only [(div_le_iff₀ h.d.pos).mp h.other.1,h.d.top]
  intro k
  have hv : widths p.D (p.F (p.t+1)) p.j k ≤ p.radAt p.t p.j k := h.d.band.anti _ _
  apply hv.trans
  rcases cases p.i k with h'|h'
  · rw [←h'];exact (max_le_iff.mp h.thin).2
  rw [←h'];exact (max_le_iff.mp h.thin).1

