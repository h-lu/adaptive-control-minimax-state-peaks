module

public import PeakReview.Proofs.LaneRound

/-! Evaluation rules for signed programs independently in every field. -/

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


instance : Add (Number n) := ⟨Number.sum⟩
instance : Sub (Number n) := ⟨Number.diff⟩
instance : Mul (Number n) := ⟨Number.mul⟩
instance : Neg (Number n) := ⟨Number.flip⟩
instance : Div (Number n) := ⟨Number.div⟩
instance : Min (Number n) := ⟨Number.low⟩
instance : Max (Number n) := ⟨Number.high⟩

namespace BatchOp
scoped infix:50 " ≤ᵥ " => Number.le
scoped infix:50 " <ᵥ " => Number.lt
scoped infixl:35 " ∧ᵥ " => Test.both
scoped infixl:30 " ∨ᵥ " => Test.either
scoped prefix:40 " ¬ᵥ " => Test.flip
scoped notation "Nᵥ" => (Number.fixed _ 1048576)
end BatchOp

open scoped BatchOp
namespace Test
variable (a b : Test n) (j : ℕ)

@[simp] theorem val_flip : (¬ᵥ a).val j = !(a.val j) := rfl
@[simp] theorem val_both : (a ∧ᵥ b).val j = (a.val j && b.val j) := rfl
@[simp] theorem val_either : (a ∨ᵥ b).val j = (a.val j || b.val j) := rfl
@[simp] theorem val_fixed (b : Bool) : (fixed n b).val j = b := rfl
end Test

namespace Number
variable (a b : Number n) (j : ℕ)
@[simp] theorem val_sum : (a+b).val j = a.val j + b.val j := rfl
@[simp] theorem val_diff : (a-b).val j = a.val j - b.val j := rfl
@[simp] theorem val_flip : (-a).val j = -a.val j := rfl
@[simp] theorem val_mul : (a*b).val j = a.val j*b.val j := rfl
@[simp] theorem val_div : (a/b).val j = a.val j/b.val j := rfl
@[simp] theorem val_ceil : (a.ceil b).val j = roundUp (a.val j) (b.val j) := rfl
@[simp] theorem val_scale (k : ℕ) : (a.scale k).val j = (k:ℤ)*a.val j := rfl
@[simp] theorem val_le : (a ≤ᵥ b).val j = decide (a.val j ≤ b.val j) := rfl
@[simp] theorem val_lt : (a <ᵥ b).val j = decide (a.val j < b.val j) := by
  change (!decide (b.val j ≤ a.val j)) = _
  apply Bool.eq_iff_iff.mpr;simp
@[simp] theorem val_min : (min a b).val j = min (a.val j) (b.val j) := by
  change (bif decide (a.val j ≤ b.val j) then a.val j else b.val j) = _
  simp [Bool.cond_eq_ite,min_def]
@[simp] theorem val_max : (max a b).val j = max (a.val j) (b.val j) := by
  change (bif decide (a.val j ≤ b.val j) then b.val j else a.val j) = _
  simp [Bool.cond_eq_ite,max_def]
@[simp] theorem val_choose (e : Test n) :
    (choose e a b).val j = if e.val j then a.val j else b.val j := by
  change (bif e.val j then a.val j else b.val j) = _
  rw [Bool.cond_eq_ite]
@[simp] theorem val_nat (k : ℕ) : (OfNat.ofNat k : Number n).val j = (k : ℤ) := rfl
@[simp] theorem val_fixed (k : ℕ) : (fixed n k).val j = (k:ℤ) := rfl

def down (a : Number n) := a.shift 20
def up (a : Number n) := a.upShift 20
def half (a : Number n) := a.shift 1
def mean (a : Number n) := a.upShift 1
@[simp] theorem val_down : a.down.val j = a.val j/tScale := rfl
@[simp] theorem val_up : a.up.val j = roundUp (a.val j) tScale := rfl
@[simp] theorem val_half : a.half.val j = a.val j/2 := rfl
@[simp] theorem val_mean : a.mean.val j = roundUp (a.val j) 2 := rfl

@[simp] theorem val_cond (p : Prop) [Decidable p] :
    (if p then a else b).val j = if p then a.val j else b.val j := by split <;> rfl
end Number

