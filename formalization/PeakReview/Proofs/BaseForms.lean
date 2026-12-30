module

public import PeakReview.Proofs.BaseCover

/-! Linear forms for the ambiguity magnitudes, response endpoints and the four families of base cuts. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

open Poly

variable {z : SecKey} {w : SectionData} {b : SecBase} {i : Fin 2}
  {p q u : Vec 5} {C D : DomainCell 5} {L K : List LF} {f g lo hi : LF} {r : RowRange}

namespace Base

def a (z : SecKey) := hscale z.e (lu+hscale z.σ lv)
def height (z : SecKey) : LF :=
  match z.orientation with
  | .pp => a z
  | .mp => lu
  | .mm => lv
def lim (z : SecKey) : LF :=
  match z.orientation with
  | .pp => 0
  | .mp => lv
  | .mm => lu
def limAt (z : SecKey) (j : Fin 2) := if z.zone ≠ 0 ∧ j = z.row then lim z else 0
def cap (z : SecKey) (j : Fin 2) := if j = z.row then lSum-hscale 2 (height z) else lSum
def init (z : SecKey) := [lk-lu,lp-lv,a z,lc-a z]
def common (z : SecKey) := init z ++ [lc-hscale 2 lp]
def make (z : SecKey) (rules : List LF) (v : ℤ × ℤ) : SecBase :=
  ⟨common z ++ rules,fun j => ⟨0,cap z j,limAt z j⟩,v⟩
def large (z : SecKey) : SecBase :=
  ⟨init z ++ [lk-height z,lc+lk-height z-hscale 2 lp],
    fun j => ⟨hscale 2 (lp+lc)-cap z (1-j),cap z j,limAt z j⟩,(1,2)⟩
def capped (z : SecKey) (high : Bool) : SecBase :=
  ⟨common z ++ [lk+lp-lc,if high then height z-lp else lp-height z],
    fun j => ⟨0,if high ∧ j = z.row then cap z j else lSum-hscale 2 lp,limAt z j⟩,(0,1)⟩
def diff := lk-lp
def first (z : SecKey) := make z [hscale 4 diff-hscale 3 lc,lc-hscale 4 lp] (1,1)
def second (z : SecKey) :=
  make z [hscale 3 lc-hscale 4 diff,hscale 2 diff-lc,hscale 2 lc-hscale 5 lp] (8,7)
def third (z : SecKey) :=
  make z [lc-hscale 2 diff,hscale 4 diff-lc,hscale 3 lc-hscale 8 lp] (4,3)
def fourth (z : SecKey) := make z [lc-hscale 4 diff,hscale 5 lc-hscale 16 lp] (8,5)
def basic (z : SecKey) := make z [] (1,1)

theorem bases (z : SecKey) : sectionBases z =
    match z.family with
    | .large => [large z]
    | .capped => [capped z true,capped z false]
    | .full => [basic z]
    | .wide => if z.special then [first z,second z,third z,fourth z] else [basic z] := by
  rcases z with ⟨f,o,k,j⟩
  cases f <;> cases o <;> rfl

theorem lp_form (w : SectionData) : form lp w.base = w.p := by rw [lp,at_atom];rfl
theorem lk_form (w : SectionData) : form lk w.base = w.k := by rw [lk,at_atom];rfl
theorem lu_form (w : SectionData) : form lu w.base = w.u := by rw [lu,at_atom];rfl
theorem lv_form (w : SectionData) : form lv w.base = w.v := by rw [lv,at_atom];rfl
theorem lc_form (w : SectionData) : form lc w.base = 1 := by rw [lc,at_atom];rfl

theorem a_form (z : SecKey) (w : SectionData) : form (a z) w.base = w.a z := by
  rw [a,form_scale,form_add,form_scale,lu_form,lv_form];rfl

theorem height_form (d : Data z w) : form (height z) w.base = w.h z := by
  have hh := d.a.1
  cases ho : z.orientation <;>
    simp [height,ho,a_form,lu_form,lv_form,SectionData.h,SectionData.a,SecKey.σ,SecKey.e] at hh ⊢
  · exact ⟨d.v.1,d.u.1⟩
  · rw [max_eq_left (by linarith : w.v ≤ w.u),max_eq_right (by linarith [d.v.1])]
  rw [max_eq_right (by linarith : w.u ≤ w.v),max_eq_right (by linarith [d.u.1])]

theorem cap_form (d : Data z w) (i : Fin 2) : form (cap z i) w.base = w.top z i := by
  unfold cap SectionData.top
  split <;> simp [form_sub,form_scale,total_form,height_form d]

theorem lim_form (d : Data z w) (i : Fin 2) : form (limAt z i) w.base = rowLimit z w i := by
  have hh := d.a.1
  cases ho : z.orientation <;>
    simp [limAt,lim,ho,rowLimit,zero_form,SectionData.a,SecKey.σ,SecKey.e] at hh ⊢
  · rw [min_eq_right hh]
    split <;> simp [lv_form,zero_form]
  rw [min_eq_left hh]
  split <;> simp [lu_form,zero_form]

