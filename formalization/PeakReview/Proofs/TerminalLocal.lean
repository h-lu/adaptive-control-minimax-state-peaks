module

public import PeakReview.Proofs.TerminalForward
public import PeakReview.Proofs.CellConserve

/-! The full nine-coordinate conservation theorem and reduction to checked coverage. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

namespace E7
variable {i : Fin 32} {c₀ : Cell 9}

theorem repack (i : Fin 32) (c : Cell 9) :
    cell9 (initZ i c) (initV i c) (initX i c) (c 6) (c 7) (c 8) = c := by
  ext j;fin_cases j <;> rfl

theorem local_step (h : termBad i H c₀) :
    ∃ b, termContract i c₀ = some b ∧ termBad i H b := by
  obtain ⟨hs,hi,hsign,hp,hn⟩ := h
  have hz : rayIn tScale (initZ i c₀) H.z :=
    ray_of_cell hsign.1 (hi 0) (hi 1) (hs 0).1 (hs 1).1
  have hv : rayIn tScale (initV i c₀) H.v :=
    ray_of_cell hsign.2.1 (hi 2) (hi 3) (hs 2).1 (hs 3).1
  have hx : rayIn tScale (initX i c₀) H.x :=
    ray_of_cell hsign.2.2 (hi 4) (hi 5) (hs 4).1 (hs 5).1
  have ha : magIn tScale (c₀ 6) H.a := ⟨(hs 6).1,hi 6⟩
  have hb : magIn tScale (c₀ 7) H.b := ⟨(hs 7).1,hi 7⟩
  have hq : holdsI tScale (c₀ 8) H.q := hi 8
  have hq' : sub (termQ (i.val/8)) (c₀ 8) := ⟨(hs 8).1,(hs 8).2.2⟩
  obtain ⟨b,he,hb',hs'⟩ := run_ok hp hn hz hv hx ha hb hq (hs 6).2.2 (hs 7).2.2 hq'
  rw [repack] at hs'
  exact ⟨b,(agree i c₀).trans he,sub_trans hs hs',hb',hsign,hp,hn⟩

end E7

theorem termLocal : Claim.termLocal := by
  intro i p
  refine ⟨fun _ => E7.local_step,?_⟩
  intro c h
  obtain ⟨b,hb,hs,hi,hsign,hp,hn⟩ := E7.local_step h
  rw [termNode,hb]
  have hh := conserve (termBad i p) ![3,3,5,5,5,5,6,6,12] hi
    (fun _ hs' h' => ⟨sub_trans hs hs',h',hsign,hp,hn⟩)
  dsimp only
  cases he : bisectI ![3,3,5,5,5,5,6,6,12] b <;> rw [he] at hh <;> exact hh

theorem terminal_of_coverage (hc : ∀ i, ∃ k, verifyTree (termNode i) k (termRoot i) = true) :
    Claim.terminal := by
  intro d p hp
  obtain ⟨i,hi,hs,hv⟩ := termEntry d p hp
  obtain ⟨k,hk⟩ := hc i
  by_contra hn
  exact treeSound _ _ _ (termLocal i p).2 k _ hk ⟨covered_self hv,hv,hs,hi.symm ▸ hp,hn⟩

theorem terminal_of_trees (hc : Claim.termTrees) : Claim.terminal :=
  terminal_of_coverage fun i => ⟨144,hc i⟩

