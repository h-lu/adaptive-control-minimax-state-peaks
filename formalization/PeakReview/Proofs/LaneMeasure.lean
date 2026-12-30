module

public import PeakReview.Proofs.LaneCuts

/-! Both signs of a measured support, including the two degenerate denominator cases. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp

variable {x y z a b k j : ℕ} {f g h : ℕ → ℕ}

open scoped BatchOp

variable {i : Fin 32} {c t : Cell 9}


@[simp] theorem decide_ite {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if decide p = true then a else b) = if p then a else b := by
  by_cases h : p <;> simp [h]

@[simp] theorem band_get (x y : Number n) :
    (Band.mk x y).get j = ZI.mk (x.val j) (y.val j) := rfl

@[simp high] theorem pick_lt (a b x y : Number n) :
    (Number.choose (a <ᵥ b) x y).val j =
    if a.val j < b.val j then x.val j else y.val j := by
  rw [Number.val_choose,Number.val_lt,decide_ite]

@[simp high] theorem pick_le (a b x y : Number n) :
    (Number.choose (a ≤ᵥ b) x y).val j =
    if a.val j ≤ b.val j then x.val j else y.val j := by
  rw [Number.val_choose,Number.val_le,decide_ite]

@[simp high] theorem band_lt (a b : Number n) (x y : Band n) :
    (Band.choose (a <ᵥ b) x y).get j =
    if a.val j < b.val j then x.get j else y.get j := by
  rw [choose_val,Number.val_lt,decide_ite]

def axis (best x d c : Band n) (e u : Number n) (det : Band n) : Band n :=
  let l := c.lo+e
  let h := c.hi+e
  let p := l*Number.choose (0 ≤ᵥ l) x.lo x.hi + u*det.lo
  let q := h*Number.choose (0 ≤ᵥ h) x.hi x.lo + u*det.hi
  Band.choose (0 <ᵥ d.lo)
    ⟨min best.lo (p/Number.choose (0 ≤ᵥ p) d.hi d.lo),
     min best.hi (q.ceil (Number.choose (0 ≤ᵥ q) d.lo d.hi))⟩
    (Band.choose (0 <ᵥ d.hi)
      ⟨min best.lo (Number.choose (p <ᵥ 0) (-52428800) 0),best.hi⟩ best)

theorem axis_val (best x d c : Band n) (e u : Number n) (det : Band n) :
    (axis best x d c e u det).get j = axisCut false 1 (-50*tScale)
      (best.get j) (x.get j) (d.get j) (c.get j) (e.val j) (u.val j) (det.get j) := by
  simp [axis,axisCut]
  rfl

def measured (p q : Pair n) (det c : Band n) (A B e : Number n) : Band n :=
  let init : Band n := ⟨(A*p.x.lo+B*p.y.lo).down,(A*p.x.hi+B*p.y.hi).up⟩
  let u := axis init p.x q.x c e B det
  let t := axis u p.y q.y (c.sign (p.pos == q.pos)) e A det
  ⟨max (-52428800) t.lo,max (-52428800) t.hi⟩

theorem measured_val (p q : Pair n) (det c : Band n) (A B e : Number n) :
    (measured p q det c A B e).get j = measuredI false tScale (p.get j) (q.get j)
      (det.get j) (c.get j) (A.val j) (B.val j) (e.val j) := by
  unfold measured measuredI
  simp only [band_get,Number.val_max,Number.val_flip,← lo_get,← hi_get,axis_val,
    sign_val',x_get,y_get,pos_get]
  rfl

structure Bounds (n : ℕ) where
  r : Number n
  s : Number n
  half : Number n
  bias : Number n
  both : Number n

def Bounds.get (p : Bounds n) (j : ℕ) : BoundsI :=
  ⟨p.r.val j,p.s.val j,p.half.val j,p.bias.val j,p.both.val j⟩

def fromSlab (p q : Pair n) (det c d : Band n) (a b g : Number n) : Bounds n :=
  let f := measured p q det
  let pos := f c 1048576 1048576 1048576
  let neg := f c.neg 1048576 1048576 1048576
  let u := (f c (1048576-a) (1048576-b) (1048576-g)).hi
  let l := (f c.neg (1048576-a) (1048576-b) (1048576-g)).hi
  ⟨(pos.hi+neg.hi).mean,
   ((f d 1048576 1048576 1048576).hi + (f d.neg 1048576 1048576 1048576).hi).mean,
   (max (u+neg.hi) (l+pos.hi)).mean,
   max (u+(neg.hi-pos.lo).mean) (l+(pos.hi-neg.lo).mean),u+l⟩

theorem from_val (p q : Pair n) (det c d : Band n) (a b g : Number n) :
    (fromSlab p q det c d a b g).get j = fromSlabI false tScale (p.get j) (q.get j)
      (det.get j) (c.get j) (d.get j) (a.val j) (b.val j) (g.val j) := by
  simp only [fromSlab,fromSlabI,Bounds.get,Number.val_max,Number.val_sum,Number.val_diff,
    Number.val_mean,← lo_get,← hi_get,measured_val,neg_val,val_N]

