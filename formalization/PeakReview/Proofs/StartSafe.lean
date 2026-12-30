module

public import PeakReview.Proofs.StartNext

/-! Induction over the observations following a permitted nonzero first action. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

namespace Start

variable {U V : ℝ} {B C : Rows 2}

def aux (D H : ℝ) (B : Rows 2) (x : Point) :=
  ∀ i, 1/2 ≤ widths D B i (other i) →
    |x i| ≤ 1+D*H*decay (widths D B i i) (widths D B i (other i))

theorem step_aux (h : Budget D H) (hb : Band D B C x y) (hx : ‖x‖ ≤ H ∨ aux D H B x) :
    aux D H C y := by
  intro i he
  let r := D*decay (widths D B i i) (widths D B i (other i))
  let t := D*decay (widths D C i i) (widths D C i (other i))
  have hp := h.pos
  have hold : 1/2 ≤ widths D B i (other i) := he.trans (hb.anti i _)
  have hr : 0 ≤ r := mul_nonneg hp.le (decay_nonneg (width_bounds hp hb.old _ _).2
    (width_bounds hp hb.old _ _).2 (by linarith))
  have hrt : r ≤ t := mul_le_mul_of_nonneg_left (decay_mono (hb.anti i i) (hb.anti i _)
    (by linarith)) hp.le
  have ht : t ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left (decay_le_two (width_bounds hp hb.new i i).1 he) hp.le,h.low]
  have hx' : |x i| ≤ H*(1+r) := by
    rcases hx with hx|hx
    · linarith [(abs_coord x i).trans hx,mul_nonneg (show 0 ≤ H by linarith [h.base]) hr]
    unfold r
    linarith [h.base,hx i hold]
  apply (hb.decay i he).trans
  have he' : (t-r)*(1+r) ≤ t := by nlinarith
  have h₀ : 0 ≤ H := by linarith [h.base]
  have he₁ := mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hrt)
  have he₂ := mul_le_mul_of_nonneg_left he' h₀
  unfold r t at he₁ he₂
  linarith

theorem step_safe (h : Budget D H) (hb : Band D B C x y)
    (hs : safe D B x) (hz : ‖x‖ ≤ P D) (ha : aux D H B x) : safe D C y := by
  intro i
  apply h.next (width_bounds h.pos hb.new i i).1 (hb.anti i i) (width_bounds h.pos hb.old _ _).2
    (width_bounds h.pos hb.new i (other i)).1 (hb.anti i _) (width_bounds h.pos hb.old _ _).2
    ((abs_coord x i).trans hz) (hs i) (ha i) (hb.clip i) ((abs_coord y _).trans (hb.norm hs))
    (hb.simple _ i) (abs_nonneg _)

theorem trajectory {F : ℕ → Rows 2} {X : ℕ → Point}
    (h : Budget D H) (h₀ : ‖X 0‖ ≤ H) (hm : ∀ i, |X 0 i| ≤ 1 ∨ |X 0 (other i)| ≤ 1)
    (hb : ∀ t, Band D (F t) (F (t+1)) (X t) (X (t+1))) (t : ℕ) :
    ‖X t‖ ≤ P D ∧ safe D (F t) (X t) ∧ (t=0 ∨ aux D H (F t) (X t)) := by
  induction t with
  | zero =>
    refine ⟨h₀.trans h.first_le,?_,Or.inl rfl⟩
    intro i
    apply (weight_le h.pos (hb 0).old i _).trans
    rcases hm i with h'|h' <;> linarith [h.size,(abs_coord (X 0) i).trans h₀,
      (abs_coord (X 0) (other i)).trans h₀]
  | succ t ih =>
    refine ⟨(hb t).norm ih.2.1,?_,Or.inr (step_aux h (hb t) (ih.2.2.imp_left (by rintro rfl;exact h₀)))⟩
    rcases ih.2.2 with rfl|ha
    · exact band_first h h₀ hm (hb _)
    exact step_safe h (hb _) ih.2.1 ih.1 ha

