module

public import PeakReview.Proofs.ProjectionSigns

/-! Produce a common clipped base that is generic for both response families and retains the actual point. -/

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

def width (r : RowRange) := r.cap-r.floor

def core (b : SecBase) := (startCube 4).planes ++ b.cuts ++
  [width (b.ranges 0), width (b.ranges 1), lc]

def fitsRange (z : SecKey) (w : SectionData) (i : Fin 2) (r : RowRange) :=
  form r.floor w.base ≤ w.response i ∧ w.response i ≤ form r.cap w.base ∧
    form r.limit w.base = rowLimit z w i

def lowerOK (w : SectionData) (v : ℤ × ℤ) :=
  0 < v.2 ∧ 0 ≤ v.1 ∧ (v.1:ℝ)*w.p ≤ v.2*w.q

structure Ready (z : SecKey) (w : SectionData) (b : SecBase) : Prop where
  member : b ∈ sectionBases z
  base : feasible b.cuts w.base
  ranges : ∀ i, fitsRange z w i (b.ranges i)
  lower : lowerOK w b.lower
  room : ∃ u, strict (core b) u

theorem Data.cube (d : Data z w) : feasible (startCube 4).planes w.base := by
  apply UnitCube.box.mpr
  intro j;fin_cases j
  · exact ⟨d.p.le,d.p₁⟩
  · exact ⟨d.k.le,d.k₁⟩
  · exact ⟨d.u.1,d.u.2.trans d.k₁⟩
  exact ⟨d.v.1,d.v.2.trans d.p₁⟩

theorem Ready.fits (h : Ready z w b) (d : Data z w) : feasible (core b) w.base := by
  have hi (i : Fin 2) : 0 ≤ form (width (b.ranges i)) w.base := by
    rw [width,form_sub]
    exact sub_nonneg.mpr ((h.ranges i).1.trans (h.ranges i).2.1)
  have hc : 0 ≤ form lc w.base := by rw [lc,at_atom];exact zero_le_one
  simp only [feasible,core,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    or_imp,forall_and,forall_eq]
  exact ⟨⟨d.cube,h.base⟩,hi 0,hi 1,hc⟩

theorem widths (h : strict (core b) q) (i : Fin 2) :
    form (b.ranges i).floor q < form (b.ranges i).cap q := by
  have hw := h (width (b.ranges i)) (by fin_cases i <;> simp [core])
  rwa [width,form_sub,sub_pos] at hw

theorem start_cell (d : Data z w) (h : Ready z w b) (hq : strict (core b) q) :
    ∃ C, clipAll (startCube 4) b.cuts = some C ∧ BaseCell w.base q C := by
  have hc : strict (startCube 4).planes q := fun f hf => hq f (by simp [core,hf])
  have ht := hq lc (by simp [core])
  rw [lc,at_atom] at ht
  have h₀ : Preserves 4 w.base q (startCube 4) :=
    ⟨UnitCube.solid 4,d.cube,fun f hf => (hc f hf).le,
      eq_top_iff.mpr (fun _ _ => mem_tight.mpr fun f hf he => ((hc f hf).ne' he).elim)⟩
  obtain ⟨C,he,hC⟩ := h₀.all ht.le h.base (fun f hf _ => hq f (by simp [core,hf]))
  exact ⟨C,he,hC,ht,zero_le_one⟩

theorem select_row (d : Data z w) (h : Ready z w b) (hq : strict (core b) q)
    (hC : BaseCell w.base q C) (hh : Halved q C z.zone)
    (hr : Refines (breakpoints z.zone (b.ranges i)) w.base q) :
    ∃ D x, (D,x) ∈ sectionPieces C z.zone (b.ranges i) ∧
      BaseCell w.base q D ∧ Halved q D z.zone ∧ responseOn z w i x := by
  obtain ⟨hf,hc,hl⟩ := h.ranges i
  obtain ⟨lo,hi,ha,hx,hx'⟩ := adjacent hr (floor_mem ..) (cap_mem ..) (widths hq i) hf hc
  obtain ⟨D,hm,hD,hw,hb⟩ := row_cuts hC hr ha
  exact ⟨D,_,hm,hD,hh.mono hw,descriptors_on hb hD (hh.mono hw) d hl hx hx'⟩

