module

public import PeakReview.Proofs.LaneRange

/-! Projection cuts in the prescribed order. An empty band is recorded and reset in its field to keep later unused arithmetic small. -/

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


def narrow (v a w b : Band n) (p : Bool) (r : Number n) : Band n :=
  let nr := r.scale 1048576
  let u := if p then Band.choose (0 <ᵥ a.hi) (v.raise ((w.lo*b.lo-nr)/a.hi)) v else v
  let k := if p then w.hi*b.hi else -(w.lo*b.lo)
  Band.choose (0 <ᵥ a.lo) (u.cap ((nr+k).ceil a.lo)) u

theorem narrow_val (v a w b : Band n) (p : Bool) (r : Number n) (j : ℕ) :
    (narrow v a w b p r).get j =
      narrowI tScale (v.get j) (a.get j) (w.get j) (b.get j) p (r.val j) := by
  cases p <;> simp [narrow,narrowI,tScale] <;> split_ifs with h₁ h₂ h₃ <;>
    first | rfl | (exfalso; simp_all) 

def Band.clean (u : Band n) := Band.choose u.order u ⟨0,0⟩

theorem Band.keep (u : Band n) {j : ℕ} (h : ordered (u.get j)) : u.clean.get j = u.get j := by
  rw [clean,choose_val,order_val,ite_eq_left h]

structure Cut (n : ℕ) where
  p : Pair n
  a : Band n
  b : Band n
  ok : Test n

def contract (p : Pair n) (a b : Band n) (r : Number n) : Cut n :=
  let x := narrow p.x a p.y b p.pos r
  let y := narrow p.y b x.clean a p.pos r
  let c := narrow a x.clean b y.clean p.pos r
  let d := narrow b y.clean c.clean x.clean p.pos r
  ⟨⟨x.clean,y.clean,p.pos⟩,c.clean,d.clean,x.order ∧ᵥ y.order ∧ᵥ c.order ∧ᵥ d.order⟩

structure Cut.Read (c : Cut n) (j : ℕ) (p : Ray) (a b : ZI) : Prop where
  ok : c.ok.val j
  pair : c.p.get j = p
  fst : c.a.get j = a
  snd : c.b.get j = b

theorem contract_open {p : Pair n} {a b : Band n} {r : Number n} {P : Ray} {A B : ZI}
    (h : contractI tScale (p.get j) (a.get j) (b.get j) (r.val j) = some (P,A,B)) :
    (contract p a b r).Read j P A B := by
  let x := narrow p.x a p.y b p.pos r
  let y := narrow p.y b x.clean a p.pos r
  let c := narrow a x.clean b y.clean p.pos r
  let d := narrow b y.clean c.clean x.clean p.pos r
  dsimp only [contractI] at h
  obtain ⟨hx,h⟩ := Depth.keepGuard.mp h
  obtain ⟨hy,h⟩ := Depth.keepGuard.mp h
  obtain ⟨hc,h⟩ := Depth.keepGuard.mp h
  obtain ⟨hd,h⟩ := Depth.keepGuard.mp h
  dsimp only [x_get,y_get,pos_get] at hx hy hc hd h
  rw [← narrow_val] at hx hy hc hd h
  have ex := x.keep hx
  rw [← ex,← narrow_val] at hy hc hd h
  have ey := y.keep hy
  rw [← ey,← narrow_val] at hc hd h
  have ec := c.keep hc
  rw [← ec,← narrow_val] at hd h
  rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨?_,rfl,rfl,d.keep hd⟩
  change (x.order ∧ᵥ y.order ∧ᵥ c.order ∧ᵥ d.order).val j
  simp only [Test.val_both,order_val,Bool.and_eq_true]
  exact ⟨⟨⟨hx,hy⟩,hc⟩,hd⟩

def proj (p : Pair n) (a b : Band n) : Number n :=
  let i : Band n := ⟨a.lo*p.x.lo,a.hi*p.x.hi⟩
  let k : Band n := ⟨b.lo*p.y.lo,b.hi*p.y.hi⟩
  (i.diff (k.sign p.pos)).abs.lo.down

theorem proj_val (p : Pair n) (a b : Band n) (l : ℤ) (j : ℕ) :
    (proj p a b).val j = (projectionI tScale (a.get j) (b.get j) (p.get j) l).lo := by
  cases p with
  | mk x y s =>
    cases s <;> simp [proj,projectionI,Band.abs,Band.diff,Band.sign,Band.neg,negI,absI,minusI,signedI]

