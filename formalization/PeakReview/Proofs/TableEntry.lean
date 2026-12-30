module

public import PeakReview.Proofs.IntegerRatio
public import PeakReview.Proofs.Radix
public import PeakReview.Proofs.Substitute

/-! An exact arithmetic evaluator for the four successive degree tests and the final signs. -/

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

def formula (k : PlusKey) : Expression 4 := fun z =>
  let x := (z 0).fr
  let b := (z 1).fr
  let H := (z 2).fr
  let R := (z 3).fr
  let (A,den) := if k.short then ((if k.branch then 1+x else x),2)
    else if k.test = 3 then ((if k.branch then 1+b*x else x),1+b) else (x,1)
  let a := b*A
  let F := H*R
  let h := (1-b)*den+(b*den-a)*H
  let f := den-(b*den-a)*F
  let m := if k.mPos then 1-b else b-1
  let e := if k.ePos then (1 : Fraction) else -1
  let P₀ := e*den*den-A*((2-b)*den-h)
  let Q₀ := (2-b)*den-f-A*m
  let B := b*(P₀+A*Q₀)
  let r₀ := if k.short then 2*a-b*den else A*(1+b)-den
  let r := ![-den,0,a,r₀] k.test
  let u := if k.test = 0 ∨ (k.test = 3 ∧ k.branch = false) then -r else r
  let bound := if k.short then
      (if k.test = 2 ∨ (k.test = 1 ∧ k.branch = false) then b*den-r else 2*(b*den-a))
    else (if k.test = 0 then 0 else b*den-r)
  2*den*den*den-(H-F)*bound*B-b*Q₀*den*den-(P₀*m-Q₀*f)*r-b*e*P₀*(den-u)

open Fraction in
theorem reads (k : PlusKey) : Reads (formula k) (positiveForm k) := by
  intro z
  rcases k with ⟨sh,br,e,m,j⟩
  cases sh <;> fin_cases j <;>
    simp (config := {decide := true}) only [positiveForm,formula,
      Sparse.add,Sparse.sub,Sparse.neg,Sparse.mul,num 0,num 1,num 2,coord,ite_value,
      add_real,sub_real,neg_real,mul_real,num_real 0,num_real 1,num_real 2,ite_real,
      Fin.reduceFinMk,Bool.false_eq_true,ite_true,ite_false,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]

def next (f : Expression 4) (j : Fin 4) : Expression 4 :=
  substitute f j (detected 32 (stepSize j) (atWeight (2^32) (places j) f))

def test (k : PlusKey) : Bool :=
  let f := next (next (next (next (formula k) 0) 1) 2) 3
  signs 31 252 (atWeight (2^32) (places 3) f)

structure Stage (p : SP 4) (f : Expression 4) (m : ℕ) : Prop where
  boxed : Box p limits m
  normal : reduced p
  eqn : Reads f p

theorem Stage.next {p : SP 4} {f : Expression 4} {m : ℕ}
    (h : Stage p f m) (hm : 2*m < 2^32) (j : Fin 4) :
    Stage (p.bernsteinStep j) (next f j) (m*2^(limits j)) := by
  refine ⟨h.boxed.step h.normal j,reduced_step ..,?_⟩
  rw [Table.next,h.eqn.atWeight_eq,determine h.boxed h.normal hm]
  exact h.eqn.step j

theorem sound {k : PlusKey} (ht : test k = true) : (positiveForm k).cubeCheck = true := by
  obtain ⟨hp,hr⟩ := bounded k
  have h₀ : Stage (positiveForm k) (formula k) 2320 := ⟨hp,hr,reads k⟩
  have h₁ := h₀.next (by decide) 0
  have h₂ := h₁.next (by decide) 1
  have h₃ := h₂.next (by decide) 2
  have h₄ := h₃.next (by decide) 3
  dsimp only [test] at ht
  rw [h₄.eqn.atWeight_eq] at ht
  exact nonneg h₄.boxed h₄.normal (by decide) ht

