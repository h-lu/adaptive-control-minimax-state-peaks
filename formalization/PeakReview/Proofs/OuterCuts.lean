module

public import PeakReview.Proofs.BaseCell

/-! The outer cuts retain a full-dimensional choice for every adjacent interval and impose all breakpoint orders. -/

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

def apart (C : DomainCell 5) (lo hi f : LF) := holds C f lo ∨ holds C hi f

theorem apart.mono (h : apart C lo hi f) (he : within D C) : apart D lo hi f :=
  h.imp (fun h => h.mono he) (fun h => h.mono he)

theorem outer_cut (h : BaseCell p q C) (hr : Refines K p q)
    (ha : Adjacent K r q lo hi) (hL : L ⊆ K) :
    ∃ D ∈ outsidePair lo hi L C, BaseCell p q D ∧ within D C ∧ ∀ f ∈ L, apart D lo hi f := by
  induction L generalizing C with
  | nil => exact ⟨C,by simp [outsidePair],h,fun _ h => h,by simp⟩
  | cons f L ih =>
    have hf := hL (List.mem_cons_self ..)
    have hs : ∃ E ∈ (clipCell C (lo-f)).toList ++ (clipCell C (f-hi)).toList,
        BaseCell p q E ∧ within E C ∧ apart E lo hi f := by
      rcases ha.outer _ hf with he|he
      · obtain ⟨E,ht,hE,hw,hf⟩ := h.ordered hr hf ha.left he
        exact ⟨E,by simp [ht],hE,hw,.inl hf⟩
      obtain ⟨E,ht,hE,hw,hf⟩ := h.ordered hr ha.right hf he
      exact ⟨E,by simp [ht],hE,hw,.inr hf⟩
    obtain ⟨E,he,hE,hw,hf⟩ := hs
    obtain ⟨D,hd,hD,hle,ht⟩ := ih hE (fun _ hg => hL (List.mem_cons_of_mem _ hg))
    rw [outsidePair]
    refine ⟨D,List.mem_flatMap.mpr ⟨E,he,hd⟩,hD,hle.trans hw,fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl|hg
    · exact hf.mono hle
    exact ht _ hg

structure Bracket (C : DomainCell 5) (p : Vec 5) (k : Fin 3) (r : RowRange) (lo hi : LF) : Prop where
  strict : form lo (center C) < form hi (center C)
  order : form lo p ≤ form hi p
  outer : ∀ f ∈ breakpoints k r,
    (form f (center C) ≤ form lo (center C) ∧ form f p ≤ form lo p) ∨
    (form hi (center C) ≤ form f (center C) ∧ form hi p ≤ form f p)

theorem different (f g : LF) : sameH f g = false ↔ f ≠ g := by
  rw [←Bool.not_eq_true,same_iff]

theorem row_cuts (h : BaseCell p q C) {k : Fin 3} (hr : Refines (breakpoints k r) p q)
    (ha : Adjacent (breakpoints k r) r q lo hi) :
    ∃ D, (D,descriptors D k lo hi r.limit) ∈ sectionPieces C k r ∧
      BaseCell p q D ∧ within D C ∧ Bracket D p k r lo hi := by
  let K := breakpoints k r
  obtain ⟨E,h₁,hE,hEC,_⟩ := h.ordered hr (floor_mem ..) ha.left ha.floor
  obtain ⟨F,h₂,hF,hFE,_⟩ := hE.ordered hr ha.right (cap_mem ..) ha.cap
  obtain ⟨G,h₃,hG,hGF,horder⟩ := hF.ordered hr ha.left ha.right ha.order.le
  let rest := K.filter (fun f => !sameH f lo && !sameH f hi)
  obtain ⟨D,hd,hD,hDG,hout⟩ := outer_cut hG hr ha (L := rest) (fun _ h => (List.mem_filter.mp h).1)
  have hl : lo ≠ r.cap := by
    intro he;exact (ha.order.trans_le ha.cap).ne (congrArg (fun f => form f q) he)
  have hu : hi ≠ r.floor := by
    intro he;exact (ha.floor.trans_lt ha.order).ne' (congrArg (fun f => form f q) he)
  have hv : hi ≠ lo := fun he => ha.order.ne' (congrArg (fun f => form f q) he)
  have hc : clipAll E [r.cap-hi,hi-lo] = some G := by
    simp [clipAll,List.foldlM_cons,h₂,h₃]
  refine ⟨D,?_,hD,((hDG.trans hGF).trans hFE).trans hEC,
    hD.center_lt (horder.mono hDG) ha.order,hr.weaken ha.left ha.right ha.order.le,?_⟩
  · refine List.mem_flatMap.mpr ⟨lo,List.mem_filter.mpr ⟨ha.left,by simp [different,hl]⟩,
      List.mem_flatMap.mpr ⟨E,by simp [h₁],List.mem_flatMap.mpr ⟨hi,
      List.mem_filter.mpr ⟨ha.right,by simp [different,hu,hv]⟩,
      List.mem_flatMap.mpr ⟨G,by simp [hc],List.mem_map.mpr ⟨D,hd,rfl⟩⟩⟩⟩⟩
  intro f hf
  by_cases he : f = lo
  · exact .inl (by simp [he])
  by_cases he' : f = hi
  · exact .inr (by simp [he'])
  exact (hout _ (List.mem_filter.mpr ⟨hf,by simp [different,he,he']⟩)).imp
    (fun h => ⟨hD.center_le h,h hD.here⟩) fun h => ⟨hD.center_le h,h hD.here⟩

