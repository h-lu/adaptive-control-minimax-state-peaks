module

public import PeakReview.Proofs.BaseGeneric

/-! Choose consecutive breakpoints over a generic base that bracket the requested response at the closed base. -/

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

theorem Refines.on_subset (h : Refines K p q) (hL : L ⊆ K) : Refines L p q :=
  ⟨fun _ hf _ hg => h.strict _ (hL hf) _ (hL hg),
    fun _ hf _ hg => h.unique _ (hL hf) _ (hL hg)⟩

def cuts (i : Fin 3) : List LF :=
  let h := lSum-hscale 2 lk
  let p := lSum-hscale 2 lp
  if i = 0 then [h,p] else (if i = 1 then p else h) :: [lc-lk-lp,lSum-hscale 2 lc]

theorem mem_breakpoints (f : LF) (k : Fin 3) (r : RowRange) :
    f ∈ breakpoints k r ↔ f = r.floor ∨ f = r.cap ∨ f ∈ cuts k ∨
      (r.limit ≠ 0 ∧ (f = hscale 2 lc-lSum ∨ f = hscale 2 lc-lSum+hscale 2 r.limit)) := by
  unfold breakpoints
  rw [(unique_spec same_iff _).2]
  by_cases h : r.limit = 0 <;> simp [same_iff,h,cuts]

theorem floor_mem (k : Fin 3) (r : RowRange) : r.floor ∈ breakpoints k r :=
  (mem_breakpoints ..).mpr (.inl rfl)

theorem cap_mem (k : Fin 3) (r : RowRange) : r.cap ∈ breakpoints k r :=
  (mem_breakpoints ..).mpr (.inr (.inl rfl))

structure Adjacent (K : List LF) (r : RowRange) (q : Vec 5) (lo hi : LF) : Prop where
  left : lo ∈ K
  right : hi ∈ K
  floor : form r.floor q ≤ form lo q
  order : form lo q < form hi q
  cap : form hi q ≤ form r.cap q
  outer : ∀ f ∈ K, form f q ≤ form lo q ∨ form hi q ≤ form f q

theorem adjacent {x : ℝ} (ht : Refines K p q) (hl : r.floor ∈ K) (hr : r.cap ∈ K)
    (hq : form r.floor q < form r.cap q)
    (hx : form r.floor p ≤ x) (hx' : x ≤ form r.cap p) :
    ∃ lo hi, Adjacent K r q lo hi ∧ form lo p ≤ x ∧ x ≤ form hi p := by
  let A := K.toFinset.filter (fun f => form f q < form r.cap q ∧ form f p ≤ x)
  have hf : r.floor ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hl,hq,hx⟩
  obtain ⟨lo,hlo,hmax⟩ := Finset.exists_max_image A (fun f => form f q) ⟨_,hf⟩
  obtain ⟨hlm,hlq,hlp⟩ := Finset.mem_filter.mp hlo
  let B := K.toFinset.filter (fun f => form lo q < form f q)
  have hc : r.cap ∈ B := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,hlq⟩
  obtain ⟨hi,hhi,hmin⟩ := Finset.exists_min_image B (fun f => form f q) ⟨_,hc⟩
  obtain ⟨hhm,hhq⟩ := Finset.mem_filter.mp hhi
  refine ⟨lo,hi,⟨List.mem_toFinset.mp hlm,List.mem_toFinset.mp hhm,hmax _ hf,hhq,
    hmin _ hc,?_⟩,hlp,?_⟩
  · intro f h
    rcases le_or_gt (form f q) (form lo q) with he|he
    · exact .inl he
    exact .inr (hmin f (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h,he⟩))
  by_contra! h
  have hlt := ht.strict hi (List.mem_toFinset.mp hhm) _ hr (h.trans_le hx')
  have he : hi ∈ A := Finset.mem_filter.mpr ⟨hhm,hlt,h.le⟩
  exact hhq.not_ge (hmax _ he)

