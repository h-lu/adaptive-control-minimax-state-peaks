module

public import PeakReview.Proofs.MiddleOther
public import PeakReview.Proofs.Atlas.R16.Part0126
public import PeakReview.Proofs.Atlas.R20.Part0151

/-! All middle-domain signs and orderings exclude narrow inputs. Enclosing each real point by its floor and ceiling now suffices for the middle domains. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Mesh.Dual.Directions

theorem clear16 : Depth.clear 16 250 :=
  clear_of_rows (.inr (by decide)) Atlas.R16.checked

theorem clear20 : Depth.clear 20 250 :=
  clear_of_rows (.inr (by decide)) Atlas.R20.checked

theorem tiny_covered : tinyCovered := by
  intro i hi
  by_cases h16 : i = 16
  · subst i
    exact clear16
  by_cases h20 : i = 20
  · subst i
    exact clear20
  exact other i hi h16 h20

theorem terminal : Claim.terminal :=
  physical_solution tiny_covered
