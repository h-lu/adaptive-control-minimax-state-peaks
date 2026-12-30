module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Partrec
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Order.Filter.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Extracted from the Attainable proof workspace. Only rational polynomial codes
and the four primitive recursion lemmas used by PR remain. See SOURCES.md here. -/

@[expose] public section
noncomputable section
open scoped Classical

namespace Attainable

/-- A signed numerator and a denominator minus one. All codes have positive denominator. -/
abbrev Fraction := ℤ × ℕ

/-- The rational number denoted by a fraction code. -/
def rat (a : Fraction) : ℚ := (a.1 : ℚ) / ((a.2 : ℚ) + 1)

/-- A polynomial is a sum of monomials. Repeated indices encode powers. -/
abbrev Poly := List (Fraction × List ℕ)

/-- A disjunction of conjunctions. Tags 0 and 1 mean nonnegative and positive. -/
abbrev Formula := List (List (ℕ × Poly))

/-- Interpret a sparse polynomial. A constant uses the empty product. -/
def polyValue (f : Poly) (x : List ℝ) : ℝ :=
  (f.map fun t => (rat t.1 : ℝ) * (t.2.map fun j => x.getD j 0).prod).sum

/-- Semantics of a finite rational semialgebraic description. -/
def Holds (s : Formula) (x : List ℝ) : Prop :=
  ∃ clause ∈ s, ∀ atom ∈ clause,
    if atom.1 = 0 then 0 ≤ polyValue atom.2 x else 0 < polyValue atom.2 x

namespace Effective

theorem pr_pow : Primrec₂ (fun n m : ℕ => n ^ m) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem pr_sign : Primrec Equiv.intEquivNatSumNat := by
  apply Primrec.encode_iff.mp
  exact (Primrec.encode (α := ℤ)).of_eq fun z => by cases z <;> rfl

theorem pr_pos : Primrec Int.toNat := by
  have h := Primrec.sumCasesOn pr_sign (g := fun _ n => n) (h := fun _ _ => 0)
    Primrec.snd (Primrec.const 0).to₂
  exact h.of_eq fun z => by cases z <;> rfl

theorem pr_neg : Primrec (fun z : ℤ => (-z).toNat) := by
  have h := Primrec.sumCasesOn pr_sign (g := fun _ _ => 0) (h := fun _ n => n+1)
    (Primrec.const 0).to₂ (Primrec.succ.comp .snd).to₂
  apply h.of_eq
  rintro (_ | n)
  · change 0 = (-((Int.ofNat _) : ℤ)).toNat
    simp
  · rfl

end Effective
end Attainable
end
