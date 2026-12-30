module

public import PeakReview.Proofs.Apex

/-! Every point of a face lies in one of the simplices returned by the recursive pyramid algorithm. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Poly

variable {x y z : HVec n} {s : Simplex n} {w p q : Vec n} {i j k : Fin n} {a b : ℝ}

open Module Submodule

variable {P Q V W : List (HVec n)} {S T : Submodule ℝ (Vec n)} {f u v : HVec n} {r t : Vec n}

theorem apex_mem (h : 0 < W.length) : W.headD 0 ∈ W := by
  cases W with
  | nil => simp at h
  | cons u W => exact List.mem_cons_self ..

theorem in_pyramid {d : ℕ} {L : List (HVec n)}
    (hw : rankH W = d+2) (hl : W.length ≠ d+2) (hf : f ∈ P)
    (h₁ : 0 < form f (realVec (W.headD 0))) (h₂ : rankH (facet W f) = d+1)
    (h : L ∈ pyramid P d (facet W f)) :
    W.headD 0 :: L ∈ pyramid P (d+1) W := by
  rw [pyramid,ite_eq_right (not_not.mpr hw),ite_eq_right hl]
  apply List.mem_flatMap.mpr
  refine ⟨facet W f,?_,List.mem_map.mpr ⟨L,h,rfl⟩⟩
  rw [(unique_spec lists_iff _).2,List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨hf,?_⟩,rfl⟩,?_⟩
  · have hne := h₁.ne'
    rw [at_vertex] at hne
    exact bne_iff_ne.mpr fun he => hne (by rw [he,Int.cast_zero])
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨h₂.ge.trans (rank_le _),h₂⟩

theorem Face.triangulate (H : Face i P V W S) (hp : feasible P p) (hi : 0 ≤ p i)
    (hs : p ∈ S) {d : ℕ} (hd : finrank ℝ S = d+1) :
    ∃ L ∈ pyramid P d W, L.length = d+1 ∧ L ⊆ W ∧ Hull L p := by
  induction d generalizing W S p with
  | zero =>
    have hw := H.short hd
    rw [pyramid,ite_eq_left ⟨hw,H.rank.trans hd⟩]
    exact ⟨W,List.mem_singleton_self _,hw,fun _ h => h,H.covers hp hi hs⟩
  | succ d ih =>
    have hw : rankH W = d+2 := H.rank.trans hd
    by_cases hl : W.length = d+2
    · rw [pyramid,ite_eq_right (not_not.mpr hw),ite_eq_left hl]
      exact ⟨W,List.mem_singleton_self _,hl,fun _ h => h,H.covers hp hi hs⟩
    obtain ⟨Q,E⟩ := essential i S P
    have hu := apex_mem (W := W) ((show 0 < rankH W by omega).trans_le (rank_le _))
    obtain ⟨f,hf,h₁,a,ha,hp',hi',hs'⟩ := H.subtract E (by omega) hu hp hs
    obtain ⟨H',hd'⟩ := H.cut E hf
    have h₂ : finrank ℝ ↥(S ⊓ LinearMap.ker (form f)) = d+1 := by omega
    obtain ⟨L,hL,len,sub,hh⟩ := ih H' hp' hi' hs' h₂
    refine ⟨_,in_pyramid hw hl (E.sub hf) h₁ (H'.rank.trans h₂) hL,by simp [len],
      List.cons_subset.mpr ⟨hu,fun _ hv => (facet_mem.mp (sub hv)).1⟩,?_⟩
    have hh' := (Hull.scale ha (Hull.vertex (List.mem_cons_self : W.headD 0 ∈ W.headD 0 :: L))).plus
      (hh.mono (List.subset_cons_of_subset _ (fun _ h => h)))
    rwa [add_comm,sub_add_cancel] at hh'

