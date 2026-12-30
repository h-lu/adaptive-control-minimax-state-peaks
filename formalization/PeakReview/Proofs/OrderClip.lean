module

public import PeakReview.Proofs.UniqueVertices

/-! Compute the same lexicographically ordered vertices with structural list recursion. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Poly.Lattice

def ordered (x y : HVec n) : Prop := (!(List.ofFn y).lex (List.ofFn x)) = true

instance : DecidableRel (ordered (n := n)) := fun x y =>
  inferInstanceAs (Decidable ((!(List.ofFn y).lex (List.ofFn x)) = true))

theorem ordered_iff (x y : HVec n) :
    ordered x y ↔ List.ofFn x ≤ List.ofFn y := by simp [ordered]

instance : Std.Total (ordered (n := n)) :=
  ⟨fun x y => by simp only [ordered_iff];exact le_total ..⟩

instance : Std.Antisymm (ordered (n := n)) :=
  ⟨fun _ _ h h' => List.ofFn_injective
    (le_antisymm ((ordered_iff ..).mp h) ((ordered_iff ..).mp h'))⟩

instance : IsTrans (HVec n) ordered :=
  ⟨fun _ _ _ h h' => (ordered_iff ..).mpr
    (((ordered_iff ..).mp h).trans ((ordered_iff ..).mp h'))⟩

theorem sort (l : List (HVec n)) :
    l.mergeSort (fun x y => !(List.ofFn y).lex (List.ofFn x)) = l.insertionSort ordered := by
  rw [←List.mergeSort_eq_insertionSort]
  congr 1

def clip (s : DomainCell n) (f : HVec n) : Option (DomainCell n) :=
  if s.verts.all (fun x => decide (0 ≤ hdProd f x)) then some s
  else if s.verts.all (fun x => decide (hdProd f x ≤ 0)) then none
  else
    let both := (s.verts.filter fun x => decide (0 ≤ hdProd f x)) ++ attach s.planes s.verts f
    some ⟨s.planes ++ [f], (uniqueBy sameH both).insertionSort ordered⟩

theorem clip_eq : clipCell (n := n) = clip := by
  funext s f
  dsimp only [clipCell,clip,attach,trace]
  rw [sort,tabulate]

def roots (c : PivotCase) (e : EndCase) : List (Simplex 4) :=
  (((pivotHalfspaces c e).foldlM clip (startCube 3)).map StatePeaks.cones).getD []

theorem roots_eq (c : PivotCase) (e : EndCase) : pivotRoots c e = roots c e := by
  rw [pivotRoots,clipAll,clip_eq]
  rfl

