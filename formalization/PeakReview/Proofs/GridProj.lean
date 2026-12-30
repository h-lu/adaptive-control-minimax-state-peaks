module

public import PeakReview.Proofs.GridBar

/-! Transport projections, determinant cuts and the measured support routine to the signed natural representation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace GridCalc

def contractI (N : Z) (p : Beam) (a b : Bar) (r : Z) : Option (Beam × Bar × Bar) := do
  let x := narrowI N p.x a p.y b p.pos r
  guard (ordered x)
  let y := narrowI N p.y b x a p.pos r
  guard (ordered y)
  let c := narrowI N a x b y p.pos r
  guard (ordered c)
  let d := narrowI N b y c x p.pos r
  guard (ordered d)
  return (⟨x,y,p.pos⟩,c,d)

def projectionI (N : Z) (a b : Bar) (p : Beam) (limit : Z) : Bar :=
  let i : Bar := ⟨a.lo ⊠ p.x.lo,a.hi ⊠ p.x.hi⟩
  let j : Bar := ⟨b.lo ⊠ p.y.lo,b.hi ⊠ p.y.hi⟩
  let e := absI (minusI i (signedI p.pos j))
  ⟨e.lo ⊘ N, Z.low limit (roundUp e.hi N)⟩

def crossI (divisor : Z) (v z : Beam) : Bar :=
  let times := fun i j : Bar => Bar.mk (i.lo ⊠ j.lo ⊘ divisor) (roundUp (i.hi ⊠ j.hi) divisor)
  minusI (signedI z.pos (times v.x z.y)) (signedI v.pos (times v.y z.x))

def tightenI (extra : Z) (v z : Beam) (a b : Bar) (r g : Z) (det : Bar) : Bar :=
  let cap := (absI det).hi
  let cap := if 0 ≺ a.lo then Z.low cap (roundUp (extra ⊠ (v.y.hi ⊠ g ⊞ z.y.hi ⊠ r)) a.lo) else cap
  let cap := if 0 ≺ b.lo then Z.low cap (roundUp (extra ⊠ (v.x.hi ⊠ g ⊞ z.x.hi ⊠ r)) b.lo) else cap
  ⟨Z.high det.lo (∼ᶻcap), Z.low det.hi cap⟩

def slabBound (N extra : Z) (v z : Beam) (det m A B : Z) : Z :=
  let boxMax := roundUp (A ⊠ v.x.hi ⊞ B ⊠ v.y.hi) N
  let c := if 0 ≺ z.x.lo then Z.low boxMax
    (roundUp (m ⊠ v.x.hi ⊠ extra ⊞ B ⊠ det) (extra ⊠ z.x.lo)) else boxMax
  if 0 ≺ z.y.lo then Z.low c (roundUp (m ⊠ v.y.hi ⊠ extra ⊞ A ⊠ det) (extra ⊠ z.y.lo)) else c

def axisCut (fine : Bool) (extra base : Z) (best x den c : Bar) (e other : Z) (det : Bar) : Bar :=
  let l := c.lo ⊞ e
  let h := c.hi ⊞ e
  let p := l ⊠ (if 0 ≼ l then x.lo else x.hi) ⊠ extra ⊞ other ⊠ det.lo
  let q := h ⊠ (if 0 ≼ h then x.hi else x.lo) ⊠ extra ⊞ other ⊠ det.hi
  if 0 ≺ den.lo then
    ⟨Z.low best.lo (p ⊘ (extra ⊠ if 0 ≼ p then den.hi else den.lo)),
     Z.low best.hi (roundUp q (extra ⊠ if 0 ≼ q then den.lo else den.hi))⟩
  else if fine ∨ 0 ≺ den.hi then ⟨Z.low best.lo (if p ≺ 0 then base else 0), best.hi⟩
  else best

def measuredI (fine : Bool) (N : Z) (v z : Beam) (det c : Bar) (A B e : Z) : Bar :=
  let unit := if fine then N else 1
  let init : Bar := ⟨(A ⊠ v.x.lo ⊞ B ⊠ v.y.lo) ⊘ N, roundUp (A ⊠ v.x.hi ⊞ B ⊠ v.y.hi) N⟩
  let base := if fine then ∼ᶻinit.hi else ∼ᶻ50 ⊠ N
  let u := axisCut fine unit base init v.x z.x c e B det
  let t := axisCut fine unit base u v.y z.y (signedI (v.pos == z.pos) c) e A det
  ⟨Z.high base t.lo, if fine then t.hi else Z.high base t.hi⟩

structure Totals where
  r : Z
  s : Z
  half : Z
  bias : Z
  pairSum : Z

def fromSlabI (fine : Bool) (N : Z) (v z : Beam) (det : Bar) (c d : Bar) (a b g : Z) : Totals :=
  let f := measuredI fine N v z det
  let pos := f c N N N
  let neg := f (negI c) N N N
  let u := (f c (N ⊟ a) (N ⊟ b) (N ⊟ g)).hi
  let l := (f (negI c) (N ⊟ a) (N ⊟ b) (N ⊟ g)).hi
  ⟨roundUp (pos.hi ⊞ neg.hi) 2,
   roundUp ((f d N N N).hi ⊞ (f (negI d) N N N).hi) 2,
   roundUp (Z.high (u ⊞ neg.hi) (l ⊞ pos.hi)) 2,
   Z.high (u ⊞ roundUp (neg.hi ⊟ pos.lo) 2) (l ⊞ roundUp (pos.hi ⊟ neg.lo) 2), u ⊞ l⟩

def Totals.val (t : Totals) : BoundsI :=
  ⟨t.r.val,t.s.val,t.half.val,t.bias.val,t.pairSum.val⟩

variable (t : Totals) (i j w x a b : Bar) (p q : Beam) (r m g N d k A B : Z) (f : Bool)

@[simp] theorem val_r : t.r.val = t.val.r := rfl
@[simp] theorem val_s : t.s.val = t.val.s := rfl
@[simp] theorem val_half : t.half.val = t.val.half := rfl
@[simp] theorem val_bias : t.bias.val = t.val.bias := rfl
@[simp] theorem val_pair : t.pairSum.val = t.val.pairSum := rfl
@[simp] theorem val_pos : p.pos = p.val.pos := rfl

@[simp] theorem gate {α : Type} (p : Prop) [Decidable p] (z : Option α) :
    (do guard p; z) = if p then z else none := by
  by_cases h : p <;> simp [guard,h]

@[simp] theorem map_choice {α β : Type} (g : α → β) (P : Prop) [Decidable P]
    (x y : Option α) :
    (if P then x else y).map g = if P then x.map g else y.map g := by split <;> rfl

def triple (v : Beam × Bar × Bar) := (v.1.val,v.2.1.val,v.2.2.val)

@[simp] theorem contract_val :
    (contractI N p a b r).map triple =
      StatePeaks.contractI N.val p.val a.val b.val r.val := by
  simp only [contractI,StatePeaks.contractI,gate,ordered_val,narrow_val,val_x,val_y,val_pos,
    map_choice,Option.map_none,Option.pure_def,Option.map_some,triple,val_beam]

attribute [-simp] Z.le_bool Z.lt_bool in
@[simp] theorem proj_val :
    (projectionI N a b p m).val = StatePeaks.projectionI N.val a.val b.val p.val m.val := by
  simp [projectionI,StatePeaks.projectionI]

@[simp] theorem cross_val :
    (crossI d p q).val = StatePeaks.crossI d.val p.val q.val := by
  simp [crossI,StatePeaks.crossI]

attribute [-simp] Z.le_bool Z.lt_bool in
@[simp] theorem tighten_val :
    (tightenI d p q a b r g i).val =
      StatePeaks.tightenI d.val p.val q.val a.val b.val r.val g.val i.val := by
  simp [tightenI,StatePeaks.tightenI]

attribute [-simp] Z.le_bool Z.lt_bool in
@[simp] theorem slab_val :
    (slabBound N d p q r m A B).val =
      StatePeaks.slabBound N.val d.val p.val q.val r.val m.val A.val B.val := by
  simp [slabBound,StatePeaks.slabBound]

attribute [-simp] Z.le_bool Z.lt_bool in
@[simp] theorem axis_val :
    (axisCut f d k i x j a r g b).val =
      StatePeaks.axisCut f d.val k.val i.val x.val j.val a.val r.val g.val b.val := by
  simp [axisCut,StatePeaks.axisCut]

@[simp] theorem measured_val :
    (measuredI f N p q i j A B r).val =
      StatePeaks.measuredI f N.val p.val q.val i.val j.val A.val B.val r.val := by
  simp [measuredI,StatePeaks.measuredI]

@[simp] theorem from_val :
    (fromSlabI f N p q i a b A B g).val =
      StatePeaks.fromSlabI f N.val p.val q.val i.val a.val b.val A.val B.val g.val := by
  simp [fromSlabI,StatePeaks.fromSlabI,Totals.val]

