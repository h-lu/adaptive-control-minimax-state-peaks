module

import all Mathlib.Data.List.Sort
public import PeakReview.PlanarProof.SectionLattice

/-! Pointwise equality to the initial half-space enumeration. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Lattice
open Sparse.Pack.Section

theorem entries_eq : entries = List.ofFn (n := 5) := by
  funext x
  simp [entries,List.ofFn_succ]

theorem dot_eq : dot = hdProd (n := 5) := by
  funext x y
  rw [hdProd,← List.ofFn_eq_map,← entries_eq]
  change x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3 + x 4*y 4 = _
  simp [entries,add_assoc]

theorem same_eq : same = sameH (n := 5) := by
  funext x y
  simp [same,sameH,Bool.and_assoc]

theorem prim_eq : prim = primH (n := 5) := by
  funext x
  simp [primH,prim]

theorem rank_eq : rank = rankH (n := 5) := by
  funext xs
  dsimp [rankH]
  simp only [Poly.tabulate,← prim_eq]
  change (List.foldl step (0,xs) [0,1,2,3,4]).1 = _
  rw [← show List.finRange 5 = [0,1,2,3,4] by decide]
  congr 2
  funext s i
  unfold step
  dsimp
  cases s.2.find? (fun v => v i != 0) <;> rfl

theorem cross_eq : cross = crossing (n := 5) := by
  funext p x y
  simp only [cross,crossing,dot_eq,rank_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,decide_eq_true_eq,beq_iff_eq]

theorem clip_eq : clip = Poly.Lattice.clip (n := 5) := by
  funext s f
  simp only [clip,Poly.Lattice.clip,Poly.attach,Poly.trace,
    dot_eq,prim_eq,cross_eq,same_eq]

theorem cone_eq (p : List Row) (d : ℕ) : cone p d = pyramid p d := by
  induction d with
  | zero => funext v; simp only [cone,pyramid,rank_eq]
  | succ d ih =>
    funext v
    simp only [cone,pyramid,rank_eq,dot_eq,entries_eq,ih]

theorem simplices_eq : simplices = cones (n := 4) := by
  funext s
  simp only [simplices,cones,cone_eq]

theorem intervals_eq (lo hi : LF) (l : List LF) : intervals lo hi l = outside lo hi l := by
  induction l with
  | nil => funext c; rfl
  | cons f fs ih => funext c; simp only [intervals,outside,clip_eq,ih]

theorem parts_eq : parts = Sparse.Pack.Section.pieces := by
  funext s z r
  simp only [parts,Sparse.Pack.Section.pieces,multi,clipList,clip_eq,intervals_eq,same_eq]

theorem onBase_eq : onBase = baseRoots := by
  funext z b
  simp only [onBase,baseRoots,multi,clipList,clip_eq,parts_eq,simplices_eq]

theorem pieces_eq (z : SecKey) : pieces z = roots z := by
  rw [pieces,onBase_eq]
  rfl

theorem chunk_eq (z : SecKey) (i : ℕ) : chunk z i = slice z i := by
  rw [chunk,onBase_eq]
  rfl

end StatePeaks.Proof.PlanarProof.Lattice
