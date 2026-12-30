module

public import PeakReview.Proofs.MiddleFirst
public import PeakReview.Proofs.Atlas.R08.Part0122
public import PeakReview.Proofs.Atlas.R12.Part0130
public import PeakReview.Proofs.Atlas.R18.Part0032

/-! Fourteen sets of normalized inequalities, including all signs in the second domain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal
open Mesh.Dual.Directions

theorem clear8 : Depth.clear 8 250 :=
  clear_of_rows (.inl (by decide)) Atlas.R08.checked

theorem clear12 : Depth.clear 12 250 :=
  clear_of_rows (.inl (by decide)) Atlas.R12.checked

theorem clear18 : Depth.clear 18 250 :=
  clear_of_rows (.inr (by decide)) Atlas.R18.checked

theorem other (i : Fin 32) (hi : middle i) (h16 : i ≠ 16) (h20 : i ≠ 20) :
    Depth.clear i 250 := by
  by_cases h8 : i = 8
  · subst i; exact clear8
  by_cases h12 : i = 12
  · subst i; exact clear12
  by_cases h18 : i = 18
  · subst i; exact clear18
  exact first_group i hi h8 h12 h16 h18 h20

