module

public import PeakReview.Proofs.Root9
public import PeakReview.Proofs.Root10
public import PeakReview.Proofs.Root13
public import PeakReview.Proofs.Root14
public import PeakReview.Proofs.MixedSignsDone

/-! A decomposition of the depth-144 claim using the verified outer domains and eight of the middle roots. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

def rootOK (i : Fin 32) := verifyTree (termNode i) 144 (termRoot i) = true

theorem early_checks (i : Fin 32) (hi : Normal.middle i)
    (e8 : i ≠ 8) (e12 : i ≠ 12) (e16 : i ≠ 16) (e17 : i ≠ 17) (e18 : i ≠ 18)
    (e20 : i ≠ 20) (e21 : i ≠ 21) (e22 : i ≠ 22) : rootOK i := by
  by_cases h9 : i = 9
  · subst i; exact root9
  by_cases h10 : i = 10
  · subst i; exact root10
  by_cases h13 : i = 13
  · subst i; exact root13
  by_cases h14 : i = 14
  · subst i; exact root14
  exact twoSums i (by unfold Normal.middle at hi; omega)

theorem remaining (h8 : rootOK 8) (h12 : rootOK 12) (h16 : rootOK 16) (h17 : rootOK 17)
    (h18 : rootOK 18) (h20 : rootOK 20) (h21 : rootOK 21) (h22 : rootOK 22) :
    Claim.termTrees := by
  intro i
  by_cases h₀ : i.val / 8 = 0
  · exact smallCheck i h₀
  by_cases h₃ : i.val / 8 = 3
  · exact StatePeaks.Proof.largeCheck i h₃
  by_cases e8 : i = 8
  · subst i; exact h8
  by_cases e12 : i = 12
  · subst i; exact h12
  by_cases e16 : i = 16
  · subst i; exact h16
  by_cases e17 : i = 17
  · subst i; exact h17
  by_cases e18 : i = 18
  · subst i; exact h18
  by_cases e20 : i = 20
  · subst i; exact h20
  by_cases e21 : i = 21
  · subst i; exact h21
  by_cases e22 : i = 22
  · subst i; exact h22
  exact early_checks i (by unfold Normal.middle;omega) e8 e12 e16 e17 e18 e20 e21 e22

