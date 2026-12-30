module

public import PeakReview.Proofs.NormalizedProof
public import PeakReview.Proofs.SmallDone
public import PeakReview.Proofs.LargeDone

/-! Assembling terminal coverage. The actual integer tree requires a separate argument about endpoint splits. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Depth Check

def tinyCovered : Prop := ∀ i : Fin 32, middle i → Depth.clear i 250

theorem physical_solution (h : tinyCovered) : Claim.terminal := by
  apply real_of_reduction
  intro i
  by_cases h₀ : i.val / 8 = 0
  · exact .inl ⟨144,smallCheck i h₀⟩
  by_cases h₃ : i.val / 8 = 3
  · exact .inl ⟨144,StatePeaks.Proof.largeCheck i h₃⟩
  right
  have hm : middle i := by unfold middle;omega
  intro c hc hl
  exact h i hm c hc fun j =>
    (mul_le_of_le_one_right (w_pos j).le (hl j)).trans ((w_cap j).trans (by decide))

theorem integer_solution (h : tinyCovered) (g : ∀ i : Fin 32, middle i → noCollapse i) :
    Claim.termTrees := by
  intro i
  by_cases h₀ : i.val / 8 = 0
  · exact smallCheck i h₀
  by_cases h₃ : i.val / 8 = 3
  · exact StatePeaks.Proof.largeCheck i h₃
  have hm : middle i := by unfold middle;omega
  exact historyRoot (h i hm) (g i hm)

