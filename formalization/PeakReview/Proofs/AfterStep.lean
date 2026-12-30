module

public import PeakReview.Proofs.AfterScalar

/-! Propagation using the real successor and coordinate nesting alone. -/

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

theorem Maintained.other_weight (h : Maintained D B x i) (hd : D ≤ 4/3) (hp : 0 < D) :
    weight D B x (other i) ≤ 27/16 := by
  have hs := (abs_coord x i).trans (h.norm.trans (P_mono hp.le hd))
  norm_num [P] at hs
  rw [weight,twice]
  linarith only [mul_le_mul (h.thin (other i)) h.other_mag (abs_nonneg _) (by norm_num),
    mul_le_mul (h.thin i) hs (abs_nonneg _) (by norm_num)]

theorem Maintained.other_next (h : Maintained D B x i) (hd : D ≤ 4/3) (hB : Band D B C x y) :
    |y (other i)| ≤ 13/4 := by
  linarith only [hB.budget (other i),
    mul_le_mul_of_nonneg_left (h.other_weight hd hB.pos) hB.pos.le,hd]

theorem Maintained.next (h : Maintained D B x i) (hl : threshold < D) (hd : D ≤ 4/3)
    (hB : Band D B C x y) : Maintained D C y i := by
  have hn := h.other_next hd hB
  have hT : Coeff.safe D B x := by
    intro j
    rcases cases i j with rfl|rfl
    · exact h.safe
    linarith only [h.other_weight hd hB.pos,hB.pos]
  refine ⟨hB.norm hT,hn,?_,(hB.anti _ _).trans h.transverse,
    fun j => (hB.anti _ _).trans (h.thin j)⟩
  let a := widths D C i i
  let b := widths D C i (other i)
  let e := widths D B i (other i)
  let f := widths D B i i
  let s := |x i|
  let t := |x (other i)|
  let V := |y (other i)|/D
  let U := |y i|/D
  have ha : 0 ≤ a ∧ a ≤ 1 := width_bounds hB.pos hB.new _ _
  have hb : 0 ≤ b ∧ b ≤ e := ⟨(width_bounds hB.pos hB.new _ _).1,hB.anti _ _⟩
  have hf : f ≤ 1 := (width_bounds hB.pos hB.old _ _).2
  have hc : U ≤ 1/D+f*s+e*t-2*max (a*s) (b*t) := by
    have he : |y i| ≤ 1+D*(f*s+e*t)-2*D*max (a*s) (b*t) := hB.clip i
    rw [div_le_iff₀ hB.pos]
    linarith only [he,div_mul_cancel₀ (1:ℝ) hB.pos.ne']
  have hl' := bracket.1.trans hl
  have hq : 3/4 ≤ 1/D := (le_div_iff₀ hB.pos).mpr (by linarith)
  have hq' : 1/D ≤ 203/250 := (div_le_iff₀ hB.pos).mpr (by linarith)
  have ht : e*t ≤ 12/5 := by
    linarith only [mul_le_mul (show e ≤ 553/750 from h.transverse)
      (show t ≤ 13/4 from h.other_mag) (abs_nonneg _) (by norm_num)]
  have hv : e*V ≤ 12/5*(1/D) := by
    unfold V
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right hB.pos]
    linarith only [mul_le_mul (show e ≤ 553/750 from h.transverse) hn (abs_nonneg _) (by norm_num)]
  apply unscale hB.pos
  change a*U+b*V ≤ 2+2/D
  rw [show (2:ℝ)/D=2*(1/D) by ring]
  rcases le_total (1/2) a with hu|hu
  · exact After.above hq hq' hu ha.2 hb.2 hb.1 (abs_nonneg _) hf ht hv hc
  exact After.below hq hq' ha.1 hu hb.2 (abs_nonneg _) hf (div_nonneg (abs_nonneg _) hB.pos.le)
    ht hv h.safe (by linarith) hc

