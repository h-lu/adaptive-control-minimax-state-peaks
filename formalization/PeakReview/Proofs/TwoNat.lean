module

public import Statement

/-! Exact signed arithmetic by two arbitrary-precision natural numbers, with Euclidean rounding in every sign case. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace GridCalc

structure Z where
  p : ℕ
  n : ℕ

namespace Z

def val (x : Z) : ℤ := ↑x.p - ↑x.n

instance (k : ℕ) : OfNat Z k := ⟨⟨k,0⟩⟩

def plus (x y : Z) : Z := ⟨Nat.add x.p y.p,Nat.add x.n y.n⟩
def flip (x : Z) : Z := ⟨x.n,x.p⟩
def minus (x y : Z) : Z := ⟨Nat.add x.p y.n,Nat.add x.n y.p⟩
def times (x y : Z) : Z :=
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n),
   Nat.add (Nat.mul x.p y.n) (Nat.mul x.n y.p)⟩

def posDiv (x : Z) (d : ℕ) : Z :=
  bif Nat.ble x.n x.p then ⟨Nat.div (Nat.sub x.p x.n) d,0⟩
  else ⟨0,Nat.succ (Nat.div (Nat.sub (Nat.sub x.n x.p) 1) d)⟩

def quo (x y : Z) : Z :=
  bif Nat.blt y.n y.p then posDiv x (Nat.sub y.p y.n)
  else bif Nat.blt y.p y.n then flip (posDiv x (Nat.sub y.n y.p))
  else 0

def le (x y : Z) := Nat.ble (Nat.add x.p y.n) (Nat.add y.p x.n)
def lt (x y : Z) := Nat.blt (Nat.add x.p y.n) (Nat.add y.p x.n)
def low (x y : Z) := bif le x y then x else y
def high (x y : Z) := bif le x y then y else x

variable (x y : Z)

@[simp] theorem num (k : ℕ) : (OfNat.ofNat k : Z).val = ↑k := by
  change (k : ℤ) - (0 : ℕ) = _
  simp
@[simp] theorem num0 : (0 : Z).val = 0 := by rw [num]; norm_num
@[simp] theorem num1 : (1 : Z).val = 1 := by rw [num]; norm_num
@[simp] theorem num2 : (2 : Z).val = 2 := by rw [num]; norm_num
@[simp] theorem num3 : (3 : Z).val = 3 := by rw [num]; norm_num
@[simp] theorem num4 : (4 : Z).val = 4 := by rw [num]; norm_num
@[simp] theorem num5 : (5 : Z).val = 5 := by rw [num]; norm_num
@[simp] theorem num6 : (6 : Z).val = 6 := by rw [num]; norm_num
@[simp] theorem num7 : (7 : Z).val = 7 := by rw [num]; norm_num
@[simp] theorem num8 : (8 : Z).val = 8 := by rw [num]; norm_num
@[simp] theorem num9 : (9 : Z).val = 9 := by rw [num]; norm_num
@[simp] theorem num12 : (12 : Z).val = 12 := by rw [num]; norm_num
@[simp] theorem num14 : (14 : Z).val = 14 := by rw [num]; norm_num
@[simp] theorem num50 : (50 : Z).val = 50 := by rw [num]; norm_num
@[simp] theorem num1000000 : (1000000 : Z).val = 1000000 := by rw [num]; norm_num
@[simp] theorem num1048576 : (1048576 : Z).val = 1048576 := by rw [num]; norm_num

@[simp] theorem val_plus : (plus x y).val = x.val+y.val := by simp [plus,val]; ring
@[simp] theorem val_flip : (flip x).val = -x.val := by simp [flip,val]
@[simp] theorem val_minus : (minus x y).val = x.val-y.val := by simp [minus,val]; ring
@[simp] theorem val_times : (times x y).val = x.val*y.val := by simp [times,val]; ring

theorem val_posDiv {d : ℕ} (hd : 0 < d) : (posDiv x d).val = x.val/(d : ℤ) := by
  simp only [posDiv,Bool.cond_eq_ite,Nat.ble_eq]
  split
  next h =>
    change (↑((x.p-x.n)/d) : ℤ)-0 = _
    rw [sub_zero,Int.natCast_ediv,Nat.cast_sub h]
    rfl
  next h =>
    have hx : x.val = Int.negSucc (x.n-x.p-1) := by unfold val; omega
    rw [hx]
    cases d with
    | zero => contradiction
    | succ d =>
      change (0:ℤ)-↑(((x.n-x.p-1)/(d+1))+1) = Int.negSucc ((x.n-x.p-1)/(d+1))
      omega

@[simp] theorem val_quo : (quo x y).val = x.val/y.val := by
  simp only [quo,Bool.cond_eq_ite,Nat.blt_eq,Nat.sub_eq]
  split
  next h =>
    rw [val_posDiv _ (Nat.sub_pos_of_lt h),Nat.cast_sub h.le]
    rfl
  next h =>
    split
    next h' =>
      rw [val_flip,val_posDiv _ (Nat.sub_pos_of_lt h'),← Int.ediv_neg,Nat.cast_sub h'.le,neg_sub]
      rfl
    next h' =>
      rw [num0,show y.val = 0 by unfold val; omega,Int.ediv_zero]

@[simp] theorem le_true : le x y = true ↔ x.val ≤ y.val := by simp [le,val]; omega
@[simp] theorem lt_true : lt x y = true ↔ x.val < y.val := by simp [lt,val]; omega

@[simp] theorem le_bool : le x y = decide (x.val ≤ y.val) := by
  apply Bool.eq_iff_iff.mpr; simp only [le_true,decide_eq_true_eq]

@[simp] theorem lt_bool : lt x y = decide (x.val < y.val) := by
  apply Bool.eq_iff_iff.mpr; simp only [lt_true,decide_eq_true_eq]

@[simp] theorem val_low : (low x y).val = min x.val y.val := by
  simp only [low,Bool.cond_eq_ite,le_true,apply_ite val,min_def]

@[simp] theorem val_high : (high x y).val = max x.val y.val := by
  simp only [high,Bool.cond_eq_ite,le_true,apply_ite val,max_def]

@[simp] theorem val_if (p : Prop) [Decidable p] (x y : Z) :
    (if p then x else y).val = if p then x.val else y.val := apply_ite val _ _ _

