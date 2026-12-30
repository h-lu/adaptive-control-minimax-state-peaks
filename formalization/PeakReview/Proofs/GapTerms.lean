module

public import PeakReview.Proofs.RealBlend

/-! Identify the two radius charges and the credit for the tested endpoint distance. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

variable {z : SecKey} {w : SectionData} {i j : Fin 2} {g p q x y : ℝ}

variable {m : Multiplier} {s : Simplex 5} {root : SectionRoot} {v : Vec 5}
  {a b : Polarized} {t r : ℝ} {Q : Poly5}

variable {X Y X' Y' : Value} {x' : ℝ} {alt : Bool}

theorem selected_value (z : SecKey) (w : SectionData) :
    chosen z (actual z w 0) (actual z w 1) = actual z w z.row := by
  unfold chosen;generalize z.row = i;fin_cases i <;> rfl

theorem radius (z : SecKey) (w : SectionData) (i : Fin 2) :
    sectionRadius z w i =
      (actual z w i).noise*w.x/(2*w.p)+(actual z w i).mu*w.η z/(2*w.k) := rfl

namespace Data

variable (d : Data z w)
include d

theorem A : leftTerm z w (actual z w 1).x = w.p*w.a z*w.η z := d.left.symm
theorem B : rightTerm z w w.x = w.p*w.b*w.η z := d.right.symm

theorem factors : factor z w = w.k*w.α z := by
  unfold factor SectionData.α
  split
  · rfl
  exact d.kb.symm

theorem pay :
    charges z w (actual z w 0) (actual z w 1) w.x =
      2*w.k*w.p*(w.a z*sectionRadius z w 0+w.b*sectionRadius z w 1) := by
  rw [charges,d.A,d.B,radius,radius,←d.kb]
  have hp := d.p
  have hk := d.k
  field_simp
  ring

theorem plus_loss (alt : Bool) :
    credit z w alt (actual z w 0) (actual z w 1) w.x =
      2*w.k*w.p*w.α z*sectionLoss z w alt := by
  have hx : (if z.row = 0 then leftTerm z w (actual z w 1).x else rightTerm z w w.x) =
      w.p*w.α z*w.η z := by
    rw [d.A,d.B,SectionData.α];split <;> rfl
  dsimp only [credit]
  rw [hx,d.factors,selected_value,←d.kb]
  have hp := d.p
  have hk := d.k
  cases alt <;> simp only [sectionLoss,actual,Bool.false_eq_true,ite_false,ite_true] <;>
    field_simp <;> ring

theorem gap (alt : Bool) :
    objective z w alt (actual z w 0) (actual z w 1) w.x = 2*w.k*w.p*sectionGap z w alt := by
  rw [objective,d.pay,d.plus_loss,d.factors,sectionGap,←d.kb]
  ring

theorem low_eq :
    low z w (actual z w z.row) w.x = 4*w.p*w.u-2*w.k*w.p*w.b*sectionRadius z w z.row := by
  rw [low,d.B,radius,←d.kb]
  have hp := d.p
  have hk := d.k
  field_simp

theorem additional :
    extra z w (actual z w 0) (actual z w 1) w.x = extras z w := by
  dsimp only [extra,extras]
  split
  · rfl
  split
  · rw [selected_value,d.low_eq,←d.kb]
    have hp := d.p
    simp only [List.cons.injEq,and_true]
    constructor <;> field_simp <;> ring
  rfl

theorem identify (m : Multiplier) :
    expression z w m (actual z w 0) (actual z w 1) w.x =
      cost m (2*w.k*w.p*sectionGap z w m.alternate) (transferZero z w) (side m (extras z w) id) := by
  rw [expression,d.additional,d.gap]
  rfl

