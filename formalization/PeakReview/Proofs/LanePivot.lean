module

public import PeakReview.Proofs.LaneStep
public import PeakReview.Proofs.PathFail

/-! Tracking the first maximum over the nine weighted lengths, including exact equality of the two closed successors. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp BatchOp

variable {i : Fin 32} {c t : Cell 9} {j : ℕ}


structure Pick (n : ℕ) where
  tag : Number n
  peak : Number n
  size : Number n

def slot (s : Nine n) (k : Fin 9) : Pick n :=
  let w := (![3,3,5,5,5,5,6,6,12] : Fin 9 → ℕ) k
  let size := (s k).hi - (s k).lo
  ⟨Number.fixed n k.val,size.scale w,size⟩

def Pick.select (p q : Pick n) : Pick n :=
  let e := p.peak <ᵥ q.peak
  ⟨Number.choose e q.tag p.tag,Number.choose e q.peak p.peak,Number.choose e q.size p.size⟩

structure Pick.Read (p : Pick n) (j : ℕ) (c : Cell 9) (k : Fin 9) : Prop where
  tag : p.tag.val j = k.val
  peak : p.peak.val j = Depth.cost Depth.W c k
  size : p.size.val j = Depth.length (c k)

theorem slot_val (s : Nine n) (k : Fin 9) : (slot s k).Read j (read9 s j) k := by
  refine ⟨rfl,?_,rfl⟩
  fin_cases k <;> rfl

theorem Pick.Read.select {p q : Pick n} {k l : Fin 9}
    (hp : p.Read j c k) (hq : q.Read j c l) :
    (p.select q).Read j c (if Depth.cost Depth.W c k < Depth.cost Depth.W c l then l else k) := by
  split
  next h =>
    constructor <;>
      simp only [Pick.select,pick_lt,hp.peak,hq.peak,h,ite_true,hq.tag,hq.size]
  next h =>
    constructor <;>
      simp only [Pick.select,pick_lt,hp.peak,hq.peak,h,ite_false,hp.tag,hp.size]

def search (s : Nine n) (p : Pick n) (l : List (Fin 9)) :=
  l.foldl (fun p k => p.select (slot s k)) p

theorem search_val (s : Nine n) (l : List (Fin 9)) {p : Pick n} {k : Fin 9}
    (hp : p.Read j (read9 s j) k) :
    (search s p l).Read j (read9 s j) (l.foldl
      (fun k l => if Depth.cost Depth.W (read9 s j) k < Depth.cost Depth.W (read9 s j) l
        then l else k) k) := by
  induction l generalizing k p with
  | nil => exact hp
  | cons a l ih => exact ih (hp.select (slot_val s a))

def winner (s : Nine n) := search s (slot s 0) (List.finRange 9)

theorem pivot_expand (y : Cell 9) :
    pivotI Depth.W y = (List.finRange 9).foldl
      (fun k l => if Depth.cost Depth.W y k < Depth.cost Depth.W y l then l else k) 0 := by
  unfold pivotI
  dsimp only [Depth.cost,Depth.length]
  rfl

theorem winner_val (s : Nine n) :
    (winner s).Read j (read9 s j) (pivotI Depth.W (read9 s j)) := by
  rw [pivot_expand]
  exact search_val s (List.finRange 9) (slot_val s 0)

def Pick.active (p : Pick n) (k : Fin 9) :=
  (p.tag ≤ᵥ Number.fixed n k.val) ∧ᵥ (Number.fixed n k.val ≤ᵥ p.tag)

theorem Pick.Read.hit {p : Pick n} {k : Fin 9} (hp : p.Read j c k) (l : Fin 9) :
    (p.active l).val j = true ↔ l = k := by
  simp only [active,Test.val_both,Bool.and_eq_true,Number.val_le,hp.tag,Number.val_fixed,
    decide_eq_true_eq]
  omega

def split (s : Nine n) (r : Bool) : Nine n :=
  fun k =>
    let a := s k
    let m := (a.lo+a.hi).half
    let e := (winner s).active k
    bif r then ⟨Number.choose e m a.lo,a.hi⟩ else ⟨a.lo,Number.choose e m a.hi⟩

theorem split_val (s : Nine n) (r : Bool) :
    let c := read9 s j
    let k := pivotI Depth.W c
    let a := c k
    let m := (a.lo+a.hi)/2
    read9 (split s r) j = Function.update c k (bif r then ⟨m,a.hi⟩ else ⟨a.lo,m⟩) := by
  let c := read9 s j
  let k := pivotI Depth.W c
  have e := winner_val (j := j) s
  funext l
  by_cases hl : l=k
  · subst l
    rw [Function.update_self]
    have ht := (e.hit k).mpr rfl
    cases r <;> simp only [read9,split,Bool.cond_true,Bool.cond_false,band_get,Number.val_choose,ht,
      ite_true] <;> rfl
  rw [Function.update_of_ne hl]
  have ht := (e.hit l).not.mpr hl
  cases r <;> simp only [read9,split,Bool.cond_true,Bool.cond_false,band_get,Number.val_choose,
    ite_eq_right ht] <;> rfl

def splitOK (s : Nine n) := 1 <ᵥ (winner s).size

theorem split_ok (s : Nine n) (h : (splitOK s).val j) :
    bisectI Depth.W (read9 s j) =
      .branch (read9 (split s false) j) (read9 (split s true) j) := by
  rw [splitOK,Number.val_lt,val_1,(winner_val s).size] at h
  have ht := of_decide_eq_true h
  unfold Depth.length at ht
  rw [split_val,split_val]
  dsimp only [bisectI,Bool.cond_true,Bool.cond_false]
  exact ite_eq_left (by omega)

