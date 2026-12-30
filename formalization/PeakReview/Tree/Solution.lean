module

public import PeakReview.Proofs.IntegerSplit

/-! Conservation, finite sharding and integer enclosure. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- A kernel proof of this induction and of the relevant instance of conserves
is required even if the tree is recomputed exactly. -/
theorem Target.treeSound :
  ∀ (α : Type) (step : α → Decision α) (bad : α → Prop), conserves step bad →
    ∀ k c, verifyTree step k c = true → ¬bad c := by
  exact Proof.Check.treeSound

/-- Exact decomposition for a future proof in shards. A shard starting halfway
down the tree does not get a new absolute depth allowance. -/
theorem Target.sharding :
  ∀ (α : Type) (step : α → Decision α) (b k : ℕ) (c : α),
    verifyTree step k c = true ↔ ∃ pending, frontier step b k c = some pending ∧
      ∀ a ∈ pending, verifyTree step a.1 a.2 = true := by
  exact Proof.Check.sharding

/-- Quotient enclosures include negative numerators and exact division. -/
theorem Target.outward :
  ∀ p d : ℤ, 0 < d →
    (p/d)*d ≤ p ∧ p < (p/d+1)*d ∧ (roundUp p d-1)*d < p ∧ p ≤ roundUp p d*d := by
  exact Proof.Check.outward

/-- The children meet on the bisection face. They cover real points. -/
theorem Target.integerSplit :
  ∀ n : ℕ, ∀ (N : ℤ) (w : Fin (n+1) → ℤ) (c l r : Cell (n+1)), 0 < N →
  subcell c c → bisectI w c = .branch l r →
    subcell c l ∧ subcell c r ∧ ∀ x, inCell N c x ↔ inCell N l x ∨ inCell N r x := by
  exact Proof.Check.integerSplit
