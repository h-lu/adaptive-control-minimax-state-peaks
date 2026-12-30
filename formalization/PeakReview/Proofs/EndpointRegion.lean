module

public import PeakReview.Proofs.Cones

/-! The scalar half-space conditions at the five types of clipped-ratio endpoints. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Poly

theorem form_add (x y : HVec n) (p : Vec n) : form (x+y) p = form x p + form y p := by
  rw [value,plus,add_dotProduct,value,value]

theorem form_sub (x y : HVec n) (p : Vec n) : form (x-y) p = form x p - form y p := by
  rw [value,minus,sub_dotProduct,value,value]

theorem form_scale (c : ℤ) (x : HVec n) (p : Vec n) :
    form (hscale c x) p = c*form x p := by
  rw [value,scaled,smul_dotProduct,smul_eq_mul,value]

end Poly

namespace Pivot
open Poly

variable {c : PivotCase} {ep : EndCase} {x : Vec 4} {a b u : ℝ}

def test (C : ℝ → Prop) (ep : EndCase) (a b u : ℝ) :=
  let r := ep.sig*u
  let strip := fun y : ℝ => C (u-ep.sig*y) ∧ C (ep.sig*y)
  match ep.kind with
  | .zero => C (b-a)
  | .one => C (a+b-r) ∧ C (b+r-a) ∧ (ep.side ≠ 0 → C (ep.side*(r-a)))
  | .right => strip (a+b)
  | .left => strip (a-b)
  | .center => strip a

def region (C : ℝ → Prop) (c : PivotCase) (ep : EndCase) (a b u : ℝ) :=
  C (if c.small then b-a else a-b) ∧ test C ep a b u

theorem equivalent (C : ℝ → Prop) (c : PivotCase) (ep : EndCase) (x : Vec 4) :
    (∀ f ∈ pivotHalfspaces c ep, C (form f x)) ↔ region C c ep (x 0) (x 1) (x 2) := by
  rcases ep with ⟨s,l,t⟩
  cases l <;> cases hc : c.small <;>
    simp [pivotHalfspaces,region,test,hc,form_sub,form_add,form_scale,at_atom]

theorem signed (h : ep ∈ endpoints c) : ep.sig = -1 ∨ ep.sig = 1 := by
  by_cases hc : c = .twoMinusS <;> simp [endpoints,hc] at h <;>
    repeat' first | apply Or.elim h <;> clear h <;> intro h | subst ep;decide

