module

public import PeakReview.Proofs.TerminalBudget

/-! A strict real violation survives outward rounding of each of its nine coordinates by less than one lattice step. This reduction for the real claim does not assert the raw tree test. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Depth

open Check


def pointCell (N : ℤ) (x : Vec n) : Cell n :=
  fun j => ⟨⌊(N:ℝ) * x j⌋,⌈(N:ℝ) * x j⌉⟩

theorem pointIn (N : ℤ) (x : Vec n) : inCell N (pointCell N x) x :=
  fun _ => ⟨Int.floor_le _,Int.le_ceil _⟩

theorem pointSub {N : ℤ} {x : Vec n} {c : Cell n} (h : inCell N c x) :
    subcell c (pointCell N x) :=
  fun j => ⟨Int.le_floor.mpr (h j).1,Int.floor_le_ceil _,Int.ceil_le.mpr (h j).2⟩

theorem pointLength (N : ℤ) (x : Vec n) (j : Fin n) :
    length (pointCell N x j) ≤ 1 := by
  simp only [length,pointCell,sub_le_iff_le_add',Int.ceil_le_floor_add_one]

theorem pointNarrow (x : Vec 9) : narrow W 12 (pointCell tScale x) :=
  fun j => (mul_le_of_le_one_right (w_pos j).le (pointLength _ _ _)).trans (w_cap j)

theorem real_of_reduction
    (h : ∀ i, (∃ k, verifyTree (termNode i) k (termRoot i) = true) ∨
      ∀ c : Cell 9, subcell (termRoot i) c → (∀ j, length (c j) ≤ 1) →
        termContract i c = none) : Claim.terminal := by
  intro d p hp
  obtain ⟨i,hi,hs,hv⟩ := termEntry d p hp
  by_contra hn
  rcases h i with ⟨k,hk⟩|hg
  · exact treeSound _ _ _ (termLocal i p).2 k _ hk ⟨covered_self hv,hv,hs,hi.symm ▸ hp,hn⟩
  obtain ⟨b,he,_⟩ := (termLocal i p).1 _ ⟨pointSub hv,pointIn _ _,hs,hi.symm ▸ hp,hn⟩
  rw [hg _ (pointSub hv) (pointLength _ _)] at he
  contradiction

theorem terminal_of_small (ha : ∀ i, clear i 12) : Claim.terminal := by
  apply real_of_reduction
  intro i
  refine Or.inr ?_
  intro c hc hl
  exact ha i c hc (fun j => (mul_le_of_le_one_right (w_pos j).le (hl j)).trans (w_cap j))

