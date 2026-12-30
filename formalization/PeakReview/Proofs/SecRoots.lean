module

public import PeakReview.Proofs.OrderClip

/-! Evaluate the section roots with the proven structural sorting implementation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

def clipList (s : DomainCell n) (xs : List (HVec n)) := xs.foldlM Poly.Lattice.clip s

def outside (lo hi : LF) : List LF → DomainCell 5 → List (DomainCell 5)
  | [], c => [c]
  | f :: fs, c =>
    ((Poly.Lattice.clip c (lo-f)).toList ++ (Poly.Lattice.clip c (f-hi)).toList).flatMap (outside lo hi fs)

/-- Refine the base and enumerate consecutive response breakpoints in one row. -/
def pieces (s : DomainCell 5) (zone : Fin 3) (r : RowRange) :
    List (DomainCell 5 × (Fin 2 → Response)) :=
  let tests := breakpoints zone r
  (tests.filter fun lo => !sameH lo r.cap).flatMap fun lo =>
    ((Poly.Lattice.clip s (lo-r.floor)).toList).flatMap fun t =>
      (tests.filter fun hi => !sameH hi r.floor && !sameH hi lo).flatMap fun hi =>
        ((clipList t [r.cap-hi,hi-lo]).toList).flatMap fun u =>
          let rest := tests.filter fun f => !sameH f lo && !sameH f hi
          (outside lo hi rest u).map fun v => (v, descriptors v zone lo hi r.limit)

/-- Simultaneous response subdivision of both rows, followed by coning each retained base. -/
def roots (z : SecKey) : List SectionRoot :=
  (sectionBases z).flatMap fun b =>
    ((clipList (startCube 4) b.cuts).toList).flatMap fun c =>
      let halves := if z.zone = 0 then [(0 : LF)] else [lk+lp-lc,lc-lk-lp]
      halves.flatMap fun f =>
        (Poly.Lattice.clip c f).toList.flatMap fun d =>
          (pieces d z.zone (b.ranges 0)).flatMap fun (p,x) =>
            (pieces p z.zone (b.ranges 1)).flatMap fun (u,y) =>
              (cones u).map fun v => ⟨v,x,y,b.lower⟩


theorem outside_eq (lo hi : LF) (fs : List LF) :
    outsidePair lo hi fs = outside lo hi fs := by
  induction fs with
  | nil => funext c; rfl
  | cons f fs ih =>
    funext c
    rw [outsidePair,outside,Poly.Lattice.clip_eq,ih]

theorem pieces_eq : sectionPieces = pieces := by
  funext s zone r
  simp only [sectionPieces,pieces,clipAll,clipList,Poly.Lattice.clip_eq,outside_eq]

theorem roots_eq : sectionRoots = roots := by
  funext z
  simp only [sectionRoots,roots,pieces_eq,clipAll,clipList,Poly.Lattice.clip_eq]

