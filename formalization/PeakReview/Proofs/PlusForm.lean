module

public import PeakReview.Proofs.PlusScale
public import PeakReview.Proofs.Substitute

/-! Read the sparse positive polynomial at a point of the four-dimensional unit cube. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plus

open Scalar Scalar.Pair

variable {d : Pair} {l a b r w y z : ℝ} {k : PlusKey}

def numbers (short br : Bool) (j : Fin 4) (x b : ℝ) : ℝ × ℝ :=
  if short then ((if br then 1+x else x),2)
  else if j = 3 then ((if br then 1+b*x else x),1+b) else (x,1)

def sample (short : Bool) (j : Fin 4) (b A t : ℝ) :=
  ![-t,0,b*A,if short then 2*(b*A)-b*t else A*(1+b)-t] j

def magnitude (br : Bool) (j : Fin 4) (r : ℝ) :=
  if j = 0 ∨ (j = 3 ∧ br = false) then -r else r

def mount (short br : Bool) (j : Fin 4) (b A t r : ℝ) :=
  if short then (if j = 2 ∨ (j = 1 ∧ br = false) then b*t-r else 2*(b*t-b*A))
  else if j = 0 then 0 else b*t-r

def testValue (k : PlusKey) (x b H R : ℝ) :=
  let v := numbers k.short k.branch k.test x b
  let r := sample k.short k.test b v.1 v.2
  poly v.1 v.2 b H R (eBit k.ePos) (mBit k.mPos b) r
    (magnitude k.branch k.test r) (mount k.short k.branch k.test b v.1 v.2 r)

def point (x b H R : ℝ) : Vec 4 := ![x,b,H,R]

open Sparse in
theorem evaluate (k : PlusKey) (x b H R : ℝ) :
    (positiveForm k).value (point x b H R) = testValue k x b H R := by
  have h₀ : point x b H R 0 = x := rfl
  have h₁ : point x b H R 1 = b := rfl
  have h₂ : point x b H R 2 = H := rfl
  have h₃ : point x b H R 3 = R := rfl
  rcases k with ⟨sh,br,e,m,j⟩
  cases sh <;> fin_cases j <;>
    simp (config := {decide := true}) only [positiveForm,testValue,numbers,sample,magnitude,mount,poly,eBit,mBit,
      Sparse.add,Sparse.sub,Sparse.neg,Sparse.mul,num 0,num 1,num 2,coord,ite_value,
      h₀,h₁,h₂,h₃,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Fin.reduceFinMk,Bool.false_eq_true,ite_true,ite_false,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]

structure Choice (d : Pair) (short br : Bool) (j : Fin 4) (x t r w : ℝ) : Prop where
  used : short = true ∨ br = false ∨ j = 3
  x01 : x ∈ Set.Icc (0 : ℝ) 1
  pos : 0 < t
  ratio : numbers short br j x d.b = (t*d.A,t)
  proj : sample short j d.b (t*d.A) t = t*r
  abs : magnitude br j (t*r) = t*|r|
  cap : mount short br j d.b (t*d.A) t (t*r) = t*w

theorem Choice.read {short br : Bool} {j : Fin 4} {x t : ℝ} (C : Choice d short br j x t r w)
    (H : d.Concern l) (e m : Bool) :
    (positiveForm ⟨short,br,e,m,j⟩).value (point x d.b (diag d) (frac d)) =
      t^3*(2-payoff d r w (eBit e) (eBit e) (mBit m d.b)) := by
  rw [evaluate]
  dsimp only [testValue]
  rw [C.ratio]
  dsimp only
  rw [C.proj,C.abs,C.cap,poly_eq H]

