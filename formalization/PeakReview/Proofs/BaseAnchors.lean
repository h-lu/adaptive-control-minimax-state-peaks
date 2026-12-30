module

public import PeakReview.Proofs.BaseForms

/-! Integer points strictly satisfying the base inequalities and giving both rows positive width. -/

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

namespace Base

def narrow (z : SecKey) : SecKey := ⟨.full,z.orientation,0,z.row⟩

def point (z : SecKey) (p k : ℤ) : LF :=
  if z.orientation = .mm then ![p,k,3,6,100] else ![p,k,6,3,100]

def check (b : SecBase) (u : LF) := (core b).all fun f => decide (0 < hdProd f u)

theorem room {x : LF} (hc : check b x = true) : ∃ u, strict (core b) u := by
  refine ⟨Poly.realVec x,?_⟩
  intro f hf
  rw [at_vertex]
  exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hc f hf)

def test (z : SecKey) :=
  check (basic z) (point z 20 65) && check (large z) (point z 20 65) &&
    check (capped z false) (point z 40 75) &&
    (z.orientation == .mm || check (capped z true) ![30,80,41,6,100]) &&
    check (first z) (point z 10 90) && check (second z) (point z 10 75) &&
    check (third z) (point z 10 50) && check (fourth z) (point z 10 25)

theorem test_true (z : SecKey) : test z = true := by
  change test (narrow z) = true
  rcases z with ⟨f,o,k,j⟩
  change test ⟨.full,o,0,j⟩ = true
  cases o <;> fin_cases j <;> decide +kernel

theorem samples (z : SecKey) :
    (∃ u, strict (core (basic z)) u) ∧ (∃ u, strict (core (large z)) u) ∧
    (∃ u, strict (core (capped z false)) u) ∧
    (z.orientation ≠ .mm → ∃ u, strict (core (capped z true)) u) ∧
    (∃ u, strict (core (first z)) u) ∧ (∃ u, strict (core (second z)) u) ∧
    (∃ u, strict (core (third z)) u) ∧ (∃ u, strict (core (fourth z)) u) := by
  have ht := test_true z
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩ := ht
  exact ⟨room a,room b,room c,fun hn => room (d.resolve_left hn),room e,room f,room g,room h⟩

