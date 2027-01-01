module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecByBase

/-! Specialize integer linear algebra at exactly five coordinates. All
comparisons, rank pivots and retained vertices agree with the original. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Lattice
open Sparse.Pack.Section
abbrev Row := HVec 5
abbrev Cell := DomainCell 5

def dot (x y : Row) : ℤ :=
  Int.add (Int.add (Int.add (Int.add (Int.mul (x 0) (y 0)) (Int.mul (x 1) (y 1)))
    (Int.mul (x 2) (y 2))) (Int.mul (x 3) (y 3))) (Int.mul (x 4) (y 4))

def entries (x : Row) := [x 0,x 1,x 2,x 3,x 4]

def same (x y : Row) : Bool :=
  x 0 == y 0 && x 1 == y 1 && x 2 == y 2 && x 3 == y 3 && x 4 == y 4

def prim (x : Row) : Row :=
  let g := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (x 0).natAbs (x 1).natAbs)
    (x 2).natAbs) (x 3).natAbs) (x 4).natAbs
  if g ≤ 1 then x else fun i => x i / (g : ℤ)

def step (s : ℕ × List Row) (i : Fin 5) :=
  match s.2.find? (fun v => v i != 0) with
  | none => s
  | some u =>
    let reduce := fun v : Row =>
      if v i = 0 then v else prim (hscale (u i) v - hscale (v i) u)
    (s.1+1,s.2.map reduce)

def rank (xs : List Row) := (step (step (step (step (step (0,xs) 0) 1) 2) 3) 4).1

def cross (p : List Row) (x y : Row) : Bool :=
  let h := p.filter fun f => dot x f == 0 && dot y f == 0
  Nat.ble 3 h.length && Nat.beq (rank h) 3

def clip (s : Cell) (f : Row) : Option Cell :=
  if s.verts.all (fun x => decide (0 ≤ dot f x)) then some s
  else if s.verts.all (fun x => decide (dot f x ≤ 0)) then none
  else
    let neg := s.verts.filter fun x => decide (dot f x < 0)
    let added := (s.verts.filter fun x => decide (0 < dot f x)).flatMap fun x =>
      (neg.filter (cross s.planes x)).map fun y => prim (hscale (dot f x) y - hscale (dot f y) x)
    let both := (s.verts.filter fun x => decide (0 ≤ dot f x)) ++ added
    some ⟨s.planes ++ [f], (uniqueBy same both).insertionSort Poly.Lattice.ordered⟩

def cone (planes : List Row) : ℕ → List Row → List (List Row)
  | 0, vs => if vs.length = 1 ∧ rank vs = 1 then [vs] else []
  | d+1, vs =>
    if rank vs ≠ d+2 then []
    else if vs.length = d+2 then [vs]
    else
      let x := vs.headD 0
      let fs := (planes.filter fun f => dot f x != 0).map fun f =>
        vs.filter (fun v => dot f v == 0)
      let ok := fs.filter (fun a => decide (d+1 ≤ a.length) && rank a == d+1)
      let faces := uniqueBy (fun a b => a.map entries == b.map entries) ok
      faces.flatMap fun face => (cone planes d face).map (x :: ·)

def simplices (s : Cell) : List (Simplex 5) :=
  (cone s.planes 4 s.verts).map fun a => fun i => a[i.val]?.getD 0

def multi (s : Cell) (xs : List Row) := xs.foldlM clip s

def intervals (lo hi : LF) : List LF → Cell → List Cell
  | [], c => [c]
  | f :: fs, c =>
    ((clip c (lo-f)).toList ++ (clip c (f-hi)).toList).flatMap (intervals lo hi fs)

def parts (s : Cell) (zone : Fin 3) (r : RowRange) :
    List (Cell × (Fin 2 → Response)) :=
  let tests := breakpoints zone r
  (tests.filter fun lo => !same lo r.cap).flatMap fun lo =>
    ((clip s (lo-r.floor)).toList).flatMap fun t =>
      (tests.filter fun hi => !same hi r.floor && !same hi lo).flatMap fun hi =>
        ((multi t [r.cap-hi,hi-lo]).toList).flatMap fun u =>
          let rest := tests.filter fun f => !same f lo && !same f hi
          (intervals lo hi rest u).map fun v => (v, descriptors v zone lo hi r.limit)

def onBase (z : SecKey) (b : SecBase) : List SectionRoot :=
  ((multi (startCube 4) b.cuts).toList).flatMap fun c =>
    let halves := if z.zone = 0 then [(0 : LF)] else [lk+lp-lc,lc-lk-lp]
    halves.flatMap fun f =>
      (clip c f).toList.flatMap fun d =>
        (parts d z.zone (b.ranges 0)).flatMap fun (p,x) =>
          (parts p z.zone (b.ranges 1)).flatMap fun (u,y) =>
            (simplices u).map fun v => ⟨v,x,y,b.lower⟩

def pieces (z : SecKey) := (sectionBases z).flatMap (onBase z)
def chunk (z : SecKey) (i : ℕ) := (sectionBases z)[i]?.toList.flatMap (onBase z)

end StatePeaks.Proof.PlanarProof.Lattice
