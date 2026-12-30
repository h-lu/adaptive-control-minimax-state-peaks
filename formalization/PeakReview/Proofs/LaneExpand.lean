module

public import PeakReview.Proofs.LaneStride

/-! An optional rearrangement of an integer word. An active output position must read one genuine input position, the same position for all words. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes


open scoped LaneOp

variable {x y z a b k j m : ℕ}

/-- The mask is an instruction, not a statement that any test succeeded. -/
structure Move where
  distance : ℕ
  take : ℕ

def inflate (n : ℕ) : List Move → ℕ → ℕ
  | [],x => x
  | p::l,x =>
    let w := inflate n l x
    mux (selectFlag n p.take) (advanceBy w p.distance) w

theorem origin (l : List Move) (hj : j < n)
    (hp : read (inflate n l (unitWord m)) j = 1) :
    ∃ i, i < m ∧ ∀ x, read (inflate n l x) j = read x i := by
  induction l generalizing j with
  | nil =>
    refine ⟨j,?_,fun x => rfl⟩
    by_contra! h
    change read (unitWord m) j = 1 at hp
    rw [above (ones m).lt h] at hp
    contradiction
  | cons p l ih =>
    rw [inflate,select_read _ _ _ _ hj,stride_read] at hp
    by_cases h : 1 &&& read p.take j = 0
    · rw [ite_eq_left h] at hp
      obtain ⟨i,hi,hi'⟩ := ih hj hp
      exact ⟨i,hi,fun x => by rw [inflate,select_read _ _ _ _ hj,ite_eq_left h,hi']⟩
    rw [ite_eq_right h] at hp
    split at hp
    next he =>
      obtain ⟨i,hi,hi'⟩ := ih (show j-p.distance < n by omega) hp
      refine ⟨i,hi,fun x => ?_⟩
      rw [inflate,select_read _ _ _ _ hj,ite_eq_right h,stride_read,ite_eq_left he,hi']
    contradiction

/-- Shifting the flags of unused positions gives a proposed shift count per position.
The verification works even for an arbitrary schedule or a wrong length. -/
def cumulate (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,e => e
  | k+1,w,e => cumulate n k (w +ₗ w) (e +ₗ truncate n (advanceBy e w))

def plan (n : ℕ) : ℕ → ℕ → ℕ → List Move
  | 0,_,_ => []
  | k+1,b,d =>
    let w := Nat.shiftLeft 1 b
    let e := bit n d b
    let take := gate d e
    let rest := Nat.xor d take
    ⟨w,e⟩ :: plan n k (Nat.succ b) (Nat.lor rest (tailBy take w))

def schedule (n k live : ℕ) :=
  let miss := negBit n live
  let d := cumulate n k 1 miss
  plan n k 0 (gate d live)

