module

public import PeakReview.Proofs.LaneEval
public import PeakReview.Proofs.TerminalHistory

/-! Basic interval operations in a batch. All signs other than the dynamic interval orientation are fixed by the root. -/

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


structure Band (n : ℕ) where
  lo : Number n
  hi : Number n

structure Pair (n : ℕ) where
  x : Band n
  y : Band n
  pos : Bool

def Band.get (p : Band n) (j : ℕ) : ZI := ⟨p.lo.val j,p.hi.val j⟩
def Pair.get (p : Pair n) (j : ℕ) : Ray := ⟨p.x.get j,p.y.get j,p.pos⟩

variable (u v : Band n) (a b : Number n) (p : Pair n) (j : ℕ)

@[simp] theorem lo_get : (u.get j).lo = u.lo.val j := rfl
@[simp] theorem hi_get : (u.get j).hi = u.hi.val j := rfl
@[simp] theorem x_get : (p.get j).x = p.x.get j := rfl
@[simp] theorem y_get : (p.get j).y = p.y.get j := rfl
@[simp] theorem pos_get : (p.get j).pos = p.pos := rfl

@[simp] theorem val_0 : (0 : Number n).val j = 0 := rfl
@[simp] theorem val_1 : (1 : Number n).val j = 1 := rfl
@[simp] theorem val_2 : (2 : Number n).val j = 2 := rfl
@[simp] theorem val_3 : (3 : Number n).val j = 3 := rfl
@[simp] theorem val_50 : (50 : Number n).val j = 50 := rfl
@[simp] theorem val_N : (1048576 : Number n).val j = tScale := rfl

def Band.order (u : Band n) := u.lo ≤ᵥ u.hi
def Pair.order (p : Pair n) := p.x.order ∧ᵥ p.y.order
def Band.neg (u : Band n) : Band n := ⟨-u.hi,-u.lo⟩
def Band.abs (u : Band n) : Band n := ⟨max 0 (max u.lo (-u.hi)),max (-u.lo) u.hi⟩
def Band.diff (u v : Band n) : Band n := ⟨u.lo-v.hi,u.hi-v.lo⟩
def Band.sign (u : Band n) (s : Bool) := if s then u else u.neg
def Band.switch (u : Band n) (e : Test n) : Band n :=
  ⟨Number.choose e u.lo (-u.hi),Number.choose e u.hi (-u.lo)⟩
def Band.cap (u : Band n) (a : Number n) : Band n := ⟨u.lo,min u.hi a⟩
def Band.raise (u : Band n) (a : Number n) : Band n := ⟨max u.lo a,u.hi⟩
def Band.choose (e : Test n) (u v : Band n) : Band n :=
  ⟨Number.choose e u.lo v.lo,Number.choose e u.hi v.hi⟩

@[simp] theorem order_val : u.order.val j = ordered (u.get j) := rfl
@[simp] theorem pair_val : p.order.val j = rayOK (p.get j) := rfl
@[simp] theorem neg_val : u.neg.get j = negI (u.get j) := rfl
@[simp] theorem abs_val : u.abs.get j = absI (u.get j) := by simp [Band.abs,Band.get,absI]
@[simp] theorem diff_val : (u.diff v).get j = minusI (u.get j) (v.get j) := rfl
@[simp] theorem sign_val' (s : Bool) : (u.sign s).get j = signedI s (u.get j) := by cases s <;> rfl
@[simp] theorem switch_val (e : Test n) :
    (u.switch e).get j = signedI (e.val j) (u.get j) := by
  simp only [Band.switch,Band.get,Number.val_choose,Number.val_flip,signedI,negI]
  split <;> rfl
@[simp] theorem cap_val : (u.cap a).get j = capI (u.get j) (a.val j) := by simp [Band.cap,Band.get,capI]
@[simp] theorem raise_val : (u.raise a).get j = raiseI (u.get j) (a.val j) := by
  simp [Band.raise,Band.get,raiseI]
@[simp] theorem choose_val (e : Test n) :
    (Band.choose e u v).get j = if e.val j then u.get j else v.get j := by
  simp only [Band.choose,Band.get,Number.val_choose];split <;> rfl
@[simp] theorem cond_val (s : Prop) [Decidable s] :
    (if s then u else v).get j = if s then u.get j else v.get j := by split <;> rfl

def Pair.norm (p : Pair n) (a : Number n) : Pair n :=
  ⟨Band.choose (p.y.hi <ᵥ a) (p.x.raise a) p.x,
   Band.choose (p.x.hi <ᵥ a) (p.y.raise a) p.y,p.pos⟩
def Pair.sum (p : Pair n) (a : Number n) : Pair n :=
  ⟨p.x.raise (a-p.y.hi),p.y.raise (a-p.x.hi),p.pos⟩
def Pair.cap (p : Pair n) (a : Number n) : Pair n :=
  ⟨p.x.cap a,p.y.cap a,p.pos⟩
@[simp] theorem norm_val : (p.norm a).get j = minNormI (p.get j) (a.val j) := by
  simp [Pair.norm,minNormI,Pair.get]
  exact ⟨rfl,rfl⟩
@[simp] theorem sum_val : (p.sum a).get j = minSumI (p.get j) (a.val j) := by
  simp [Pair.sum,minSumI,Pair.get]
@[simp] theorem limit_val : (p.cap a).get j = limitRay (p.get j) (a.val j) := by
  simp [Pair.cap,limitRay,Pair.get]

