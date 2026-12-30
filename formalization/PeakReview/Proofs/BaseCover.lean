module

public import PeakReview.Proofs.BaseDomain

/-! Two successive subdivisions and a cone cover the original real data with the required endpoint descriptors. -/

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

theorem Ready.covers (h : Ready z w b) (d : Data z w) :
    ∃ root ∈ sectionRoots z, coveredSection z root w := by
  let tests := fun i => breakpoints z.zone (b.ranges i)
  let K := [lc,lp+lk] ++ tests 0 ++ tests 1
  obtain ⟨u,hu⟩ := h.room
  obtain ⟨q,hq,hr⟩ := refine_order (h.fits d) hu K
  obtain ⟨C,hc,hC⟩ := start_cell d h hq
  obtain ⟨f,hf,D,hd,hD,hh⟩ := halved (k := z.zone) hC (hr.on_subset (by
    intro f hm;exact List.mem_append_left _ (List.mem_append_left _ hm)))
  obtain ⟨E,x,hx,hE,hh',hx'⟩ := select_row (i := 0) d h hq hD hh
    (hr.on_subset (by intro f hm;exact List.mem_append_left _ (List.mem_append_right _ hm)))
  obtain ⟨F,y,hy,hF,_,hy'⟩ := select_row (i := 1) d h hq hE hh'
    (hr.on_subset (by intro f hm;exact List.mem_append_right _ hm))
  obtain ⟨s,hs,hp,hv⟩ := Preserves.cones (d := 4) hF.toPreserves hF.last hF.height
  refine ⟨⟨s,x,y,b.lower⟩,?_,hp,hv,h.lower.1,h.lower.2.1,h.lower.2.2,
    d.projections.1,d.projections.2,hx',hy'⟩
  refine List.mem_flatMap.mpr ⟨b,h.member,List.mem_flatMap.mpr ⟨C,by simp [hc],
    List.mem_flatMap.mpr ⟨f,hf,List.mem_flatMap.mpr ⟨D,by simp [hd],
      List.mem_flatMap.mpr ⟨(E,x),hx,List.mem_flatMap.mpr ⟨(F,y),hy,
        List.mem_map.mpr ⟨s,hs,rfl⟩⟩⟩⟩⟩⟩⟩

