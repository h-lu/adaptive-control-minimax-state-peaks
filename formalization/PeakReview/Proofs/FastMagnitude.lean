module

public import PeakReview.Proofs.Tree

/-! Unbounded natural arithmetic on magnitudes. Saturation is used only with an explicit nonnegative floor. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


scoped infixl:65 " +ₙ " => Nat.add
scoped infixl:65 " -ₙ " => Nat.sub
scoped infixl:70 " *ₙ " => Nat.mul
scoped infixl:70 " /ₙ " => Nat.div

def small (x y : ℕ) := x -ₙ (x -ₙ y)
def big (x y : ℕ) := (x -ₙ y) +ₙ y
def up (x d : ℕ) := (x +ₙ (d -ₙ 1)) /ₙ d

variable (x y d : ℕ)

@[simp] theorem small_nat : small x y = min x y := by
  change x - (x-y) = min x y
  omega
@[simp] theorem big_nat : big x y = max x y := by
  change x-y+y = max x y
  omega

@[simp] theorem cast_div : (↑(x /ₙ d) : ℤ) = ↑x / ↑d := Int.natCast_ediv x d
@[simp] theorem cast_sub : (↑(x -ₙ y) : ℤ) = max 0 ((x:ℤ)-y) := by
  rw [Nat.sub_eq]; omega

theorem ceil_eq {a k : ℤ} (hk : 0 < k) : roundUp a k = (a+(k-1))/k := by
  rw [roundUp,eq_comm,Int.ediv_eq_iff_of_pos hk]
  have h := Check.floor_bounds (-a) k hk
  constructor <;> linarith

@[simp] theorem up_val : (↑(up x d) : ℤ) = roundUp ↑x ↑d := by
  by_cases hd : d = 0
  · subst d; simp [up,roundUp]
  rw [ceil_eq (by omega : (0:ℤ) < d)]
  simp only [up,cast_div,Nat.add_eq,Int.natCast_add,cast_sub]
  rw [max_eq_right (by omega : 0 ≤ (d:ℤ) - (↑(1:ℕ):ℤ))]
  simp

theorem div_floor0 (x : ℤ) {d : ℤ} (hd : 0 ≤ d) :
    (max 0 x)/d = max 0 (x/d) := by
  rcases hd.eq_or_lt with rfl|hd
  · simp
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right hx,max_eq_right (Int.ediv_nonneg hx hd.le)]
  rw [max_eq_left hx,Int.zero_ediv,max_eq_left ((Int.ediv_le_iff_le_mul hd).mpr (by omega))]

theorem up_floor0 (x : ℤ) {d : ℤ} (hd : 0 ≤ d) :
    roundUp (max 0 x) d = max 0 (roundUp x d) := by
  rcases hd.eq_or_lt with rfl|hd
  · simp [roundUp]
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right hx,max_eq_right]
    rw [roundUp,neg_nonneg,Int.ediv_le_iff_le_mul hd]; omega
  rw [max_eq_left hx,max_eq_left]
  · simp [roundUp]
  rw [roundUp,neg_nonpos]
  exact Int.ediv_nonneg (by omega) hd.le

structure Band where
  l : ℕ
  h : ℕ

def Band.val (c : Band) : ZI := ⟨c.l,c.h⟩
def Band.good (c : Band) : Bool := Nat.ble c.l c.h

@[simp] theorem good_val (c : Band) : ordered c.val = c.good := by
  apply Bool.eq_iff_iff.mpr
  simp [ordered,Band.val,Band.good]

structure Duo where
  x : Band
  y : Band

def Duo.val (p : Duo) (s : Bool) : Ray := ⟨p.x.val,p.y.val,s⟩
def Duo.good (p : Duo) := p.x.good && p.y.good
@[simp] theorem duo_good (p : Duo) (s : Bool) : rayOK (p.val s) = p.good := by
  simp [rayOK,Duo.val,Duo.good]

def Duo.norm (p : Duo) (c : ℕ) : Duo :=
  ⟨⟨bif Nat.blt p.y.h c then big p.x.l c else p.x.l,p.x.h⟩,
   ⟨bif Nat.blt p.x.h c then big p.y.l c else p.y.l,p.y.h⟩⟩
def Duo.sum (p : Duo) (c : ℕ) : Duo :=
  ⟨⟨big p.x.l (c -ₙ p.y.h),p.x.h⟩,⟨big p.y.l (c -ₙ p.x.h),p.y.h⟩⟩

@[simp] theorem norm_val (p : Duo) (s : Bool) (c : ℕ) :
    minNormI (p.val s) c = (p.norm c).val s := by
  simp [minNormI,Duo.norm,Duo.val,raiseI,Band.val,Bool.cond_eq_ite]
  split_ifs <;> exact ⟨rfl,rfl⟩

@[simp] theorem sum_val (p : Duo) (s : Bool) (c : ℕ) :
    minSumI (p.val s) c = (p.sum c).val s := by
  simp only [minSumI,Duo.sum,Duo.val,raiseI,Band.val,big_nat,Nat.cast_max,cast_sub]
  congr 2 <;> omega

