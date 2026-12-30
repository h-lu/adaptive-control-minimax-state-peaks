module

public import PeakReview.Proofs.TableEntry

/-! Kernel evaluation of the 32 short and 20 long entries of the positive projection table. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

namespace Pack

variable {B : ℕ} {w : Expn n} {l : List (TermZ n)} {k : ℕ}

namespace Table

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem passed (k : PlusKey) (h : k.used = true) : test k = true := by
  rcases k with ⟨s,b,e,m,j⟩
  cases s <;> cases b <;> cases e <;> cases m <;> fin_cases j <;>
    first | exact False.elim ((by decide +kernel : ¬ _ ) h) | decide +kernel

theorem positiveTable : Claim.positiveTable := fun k h => sound (passed k h)

