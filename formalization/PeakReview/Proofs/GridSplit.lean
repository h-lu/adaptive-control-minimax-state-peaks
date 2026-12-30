module

public import PeakReview.Proofs.GridStart

/-! The least weighted maximizer and the overlapping midpoint cuts agree at arbitrary depth. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace GridCalc

def pivotI (w : Fin (n+1) → Z) (c : Frame (n+1)) :=
  let width := fun i => w i ⊠ ((c i).hi ⊟ (c i).lo)
  (List.finRange (n+1)).foldl (fun i j => if width i ≺ width j then j else i) 0

def bisectI (w : Fin (n+1) → Z) (c : Frame (n+1)) : Decision (Frame (n+1)) :=
  let i := pivotI w c
  let m := ((c i).lo ⊞ (c i).hi) ⊘ 2
  if (c i).lo ≺ m ∧ m ≺ (c i).hi then
    .branch (Function.update c i ⟨(c i).lo,m⟩) (Function.update c i ⟨m,(c i).hi⟩)
  else .fail

def liftD {α β : Type} (f : α → β) : Decision α → Decision β
  | .close => .close
  | .fail => .fail
  | .branch l r => .branch (f l) (f r)

theorem verify_val {α β : Type} (f : α → β) (s : α → Decision α) (t : β → Decision β)
    (hs : ∀ c, liftD f (s c) = t (f c)) (k : ℕ) (c : α) :
    verifyTree s k c = verifyTree t k (f c) := by
  induction k generalizing c with
  | zero => rw [verifyTree,verifyTree,←hs]; cases s c <;> rfl
  | succ k ih =>
    rw [verifyTree,verifyTree,←hs]
    cases s c <;> simp only [liftD,ih]

variable (w : Fin (n+1) → Z) (c : Frame (n+1))

attribute [-simp] Z.le_bool Z.lt_bool in
theorem pivot_val :
    pivotI w c = StatePeaks.pivotI (fun i => (w i).val) (cell c) := by
  dsimp only [pivotI,StatePeaks.pivotI]
  congr 1
  funext i j
  simp [cell]
  rfl

theorem update_val {i : Fin n} {c : Frame n} {v : Bar} :
    cell (Function.update c i v) = Function.update (cell c) i v.val := by
  funext j
  by_cases hj : j = i
  · subst j; simp [cell]
  simp [cell,Function.update_of_ne hj]

attribute [-simp] Z.le_bool Z.lt_bool in
theorem bisect_val :
    liftD cell (bisectI w c) = StatePeaks.bisectI (fun i => (w i).val) (cell c) := by
  dsimp only [bisectI,StatePeaks.bisectI]
  rw [pivot_val,apply_ite (liftD cell)]
  simp only [Z.lt_true,Z.val_quo,Z.val_plus,Z.num2,val_lo,val_hi,liftD,update_val,val_bar]
  rfl

