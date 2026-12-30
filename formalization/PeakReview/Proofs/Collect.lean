module

public import Statement

/-! Evaluation of a collected list against arbitrary real weights on the exponent vectors. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

def eval (W : Expn n → ℝ) (a : TermZ n) := (a.2:ℝ)*W a.1

def decode (a : List ℕ × ℤ) : TermZ n :=
  ((fun i => a.1[i.val]?.getD 0),a.2)

theorem decodes (a : TermZ n) : decode (List.ofFn a.1,a.2) = a := by
  refine Prod.ext ?_ rfl
  ext i
  simp [decode]

theorem gather_sum (W : Expn n → ℝ) (l) (a) :
    ((gather l a).map (eval W ∘ decode)).sum =
      (l.map (eval W ∘ decode)).sum + eval W (decode a) := by
  cases l with
  | nil => simp [gather]
  | cons b t =>
    dsimp only [gather]
    split
    · next he =>
      have hh := beq_iff_eq.mp he
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,decode,eval,Int.cast_add,hh]
      ring
    simp only [List.map_cons,List.sum_cons,Function.comp_apply]
    rw [add_comm]

theorem gathered (W : Expn n → ℝ) (l r : List (List ℕ × ℤ)) :
    ((l.foldl gather r).map (eval W ∘ decode)).sum =
      (r.map (eval W ∘ decode)).sum + (l.map (eval W ∘ decode)).sum := by
  induction l generalizing r with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons,ih,gather_sum,List.map_cons,List.sum_cons,Function.comp_apply,add_assoc]

theorem skip {α : Type} (l : List α) (f : α → ℝ) (test : α → Bool)
    (h : ∀ a, test a = false → f a = 0) :
    ((l.filter test).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases he : test a
    · simp [he,h a he,ih]
    simp [he,ih]

theorem collect (W : Expn n → ℝ) (l : List (TermZ n)) :
    ((collectTerms l).terms.map (eval W)).sum = (l.map (eval W)).sum := by
  let f := fun a : TermZ n => (List.ofFn a.1,a.2)
  let r := (l.filter (fun a => a.2 != 0)).map f
  let cmp := fun a b : List ℕ × ℤ => !b.1.lex a.1
  change (((((r.mergeSort cmp).foldl gather []).filter (fun a => a.2 != 0)).map decode).map
    (eval W)).sum = _
  rw [List.map_map,skip _ _ _ (by intro a ha;simp at ha;simp [eval,decode,ha]),
    gathered,List.map_nil,List.sum_nil,zero_add,((List.mergeSort_perm r cmp).map _).sum_eq]
  have he : (eval W ∘ decode) ∘ f = eval W := by
    funext a;exact congrArg (eval W) (decodes a)
  unfold r
  rw [List.map_map,he,skip _ _ _ (by intro a ha;simp at ha;simp [eval,ha])]

def power (x : Vec n) (e : Expn n) := ∏ i, x i ^ e i

theorem collected (l : List (TermZ n)) (x : Vec n) :
    (collectTerms l).value x = (l.map (eval (power x))).sum := collect (power x) l

