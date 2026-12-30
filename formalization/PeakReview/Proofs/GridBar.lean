module

public import PeakReview.Proofs.TwoNat

/-! Signed interval operations and the primitive one-coordinate narrowing test. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace GridCalc

scoped infixl:65 " ⊞ " => Z.plus
scoped infixl:65 " ⊟ " => Z.minus
scoped prefix:75 "∼ᶻ" => Z.flip
scoped infixl:70 " ⊠ " => Z.times
scoped infixl:70 " ⊘ " => Z.quo
scoped infix:50 " ≼ " => Z.le
scoped infix:50 " ≺ " => Z.lt

structure Bar where
  lo : Z
  hi : Z

def roundUp (x d : Z) := ∼ᶻ((∼ᶻx) ⊘ d)

def negI (x : Bar) : Bar := ⟨∼ᶻx.hi,∼ᶻx.lo⟩

def absI (x : Bar) : Bar := ⟨Z.high 0 (Z.high x.lo (∼ᶻx.hi)), Z.high (∼ᶻx.lo) x.hi⟩

def minusI (x y : Bar) : Bar := ⟨x.lo ⊟ y.hi, x.hi ⊟ y.lo⟩

def signedI (pos : Bool) (x : Bar) := if pos then x else negI x

def capI (x : Bar) (c : Z) : Bar := ⟨x.lo,Z.low x.hi c⟩

def raiseI (x : Bar) (c : Z) : Bar := ⟨Z.high x.lo c,x.hi⟩

def ordered (x : Bar) : Bool := x.lo ≼ x.hi

def unitI (N : Z) : Bar := ⟨0,N⟩

structure Beam where
  x : Bar
  y : Bar
  pos : Bool

def minNormI (p : Beam) (m : Z) : Beam :=
  ⟨if p.y.hi ≺ m then raiseI p.x m else p.x, if p.x.hi ≺ m then raiseI p.y m else p.y, p.pos⟩

def minSumI (p : Beam) (m : Z) : Beam :=
  ⟨raiseI p.x (m ⊟ p.y.hi), raiseI p.y (m ⊟ p.x.hi), p.pos⟩

def rayOK (p : Beam) := ordered p.x && ordered p.y

def narrowI (N : Z) (v a w b : Bar) (pos : Bool) (r : Z) : Bar :=
  let t := if pos ∧ 0 ≺ a.hi then raiseI v ((w.lo ⊠ b.lo ⊟ N ⊠ r) ⊘ a.hi) else v
  let k := if pos then w.hi ⊠ b.hi else ∼ᶻ(w.lo ⊠ b.lo)
  if 0 ≺ a.lo then capI t (roundUp (N ⊠ r ⊞ k) a.lo) else t

def Bar.val (x : Bar) : ZI := ⟨x.lo.val,x.hi.val⟩
def Beam.val (p : Beam) : Ray := ⟨p.x.val,p.y.val,p.pos⟩

variable (x y v a w b : Bar) (p : Beam) (m r d N : Z) (pos : Bool)

@[simp] theorem val_bar (l h : Z) : (Bar.mk l h).val = ⟨l.val,h.val⟩ := rfl
@[simp] theorem val_lo : x.lo.val = x.val.lo := rfl
@[simp] theorem val_hi : x.hi.val = x.val.hi := rfl
@[simp] theorem val_beam : (Beam.mk x y pos).val = ⟨x.val,y.val,pos⟩ := rfl
@[simp] theorem val_x : p.x.val = p.val.x := rfl
@[simp] theorem val_y : p.y.val = p.val.y := rfl
@[simp] theorem val_ite (P : Prop) [Decidable P] (x y : Bar) :
    (if P then x else y).val = if P then x.val else y.val := apply_ite Bar.val _ _ _

@[simp] theorem round_val : (roundUp m d).val = StatePeaks.roundUp m.val d.val := by
  simp only [roundUp,StatePeaks.roundUp,Z.val_flip,Z.val_quo]

@[simp] theorem neg_val : (negI x).val = StatePeaks.negI x.val := by
  simp [negI,StatePeaks.negI]
@[simp] theorem abs_val : (absI x).val = StatePeaks.absI x.val := by
  simp [absI,StatePeaks.absI]
@[simp] theorem minus_val : (minusI x y).val = StatePeaks.minusI x.val y.val := by
  simp [minusI,StatePeaks.minusI]
@[simp] theorem signed_val :
    (signedI pos x).val = StatePeaks.signedI pos x.val := by
  simp [signedI,StatePeaks.signedI]
@[simp] theorem cap_val : (capI x m).val = StatePeaks.capI x.val m.val := by
  simp [capI,StatePeaks.capI]
@[simp] theorem raise_val : (raiseI x m).val = StatePeaks.raiseI x.val m.val := by
  simp [raiseI,StatePeaks.raiseI]
@[simp] theorem ordered_val : ordered x = StatePeaks.ordered x.val := by
  apply Bool.eq_iff_iff.mpr
  simp only [ordered,StatePeaks.ordered,Z.le_true,val_lo,val_hi,decide_eq_true_eq]
@[simp] theorem unit_val : (unitI N).val = StatePeaks.unitI N.val := by
  simp [unitI,StatePeaks.unitI]

@[simp] theorem norm_val :
    (minNormI p m).val = StatePeaks.minNormI p.val m.val := by
  simp only [minNormI,StatePeaks.minNormI,val_beam,val_ite,Z.lt_true,val_hi,
    raise_val,val_x,val_y]
  congr 1

@[simp] theorem sum_val :
    (minSumI p m).val = StatePeaks.minSumI p.val m.val := by
  simp [minSumI,StatePeaks.minSumI]
  rfl

@[simp] theorem ray_val : rayOK p = StatePeaks.rayOK p.val := by
  simp [rayOK,StatePeaks.rayOK]

@[simp] theorem narrow_val :
    (narrowI N v a w b pos r).val =
    StatePeaks.narrowI N.val v.val a.val w.val b.val pos r.val := by
  simp [narrowI,StatePeaks.narrowI]

