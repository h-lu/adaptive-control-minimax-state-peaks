module

public import PeakReview.Proofs.Sparse

/-! Substitution of homogeneous vertex combinations in the pivot polynomials. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

@[simp] theorem ite_value (c : Prop) [Decidable c] (p q : SP n) (x : Vec n) :
    (if c then p else q).value x = if c then p.value x else q.value x := by split <;> rfl

theorem pivot_sub (c : PivotCase) (ep : EndCase) (j : Fin 64) (s : Simplex 4) (w : Vec 4) :
    let x := fun i => ∑ l, w l * (s l i : ℝ)
    (pivotForm c ep SP.coord j).value x = (pivotForm c ep (inputs s) j).value w := by
  rcases ep with ⟨sg,k,side⟩
  cases c <;> cases k <;>
    simp only [pivotForm,add,mul,sub,neg,num 0,num 2,num 4,byInt,coord,input,ite_value]

