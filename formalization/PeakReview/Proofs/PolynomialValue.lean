module

public import PeakReview.Proofs.Collect
public import PeakReview.Proofs.Primitive

/-! Real semantics of sparse arithmetic and homogeneous input substitution. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

theorem sum_flat {α β : Type} (l : List α) (f : α → List β) (v : β → ℝ) :
    ((l.flatMap f).map v).sum = (l.map fun a => ((f a).map v).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem power_plus (x : Vec n) (e f : Expn n) :
    power x (e+f) = power x e*power x f := by
  simp only [power,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

theorem power_one (x : Vec n) (j : Fin n) :
    power x (fun i => if i=j then 1 else 0) = x j := by
  rw [power,Finset.prod_eq_single j]
  · simp
  · intro i _ hi;simp [hi]
  simp

theorem eval_mul (x : Vec n) (a b : TermZ n) :
    eval (power x) (a.1+b.1,a.2*b.2) = eval (power x) a * eval (power x) b := by
  simp only [eval,power_plus,Int.cast_mul];ring

@[simp] theorem add (p q : SP n) (x : Vec n) : (p+q).value x = p.value x+q.value x := by
  change (collectTerms (p.terms++q.terms)).value x = _
  rw [collected,List.map_append,List.sum_append]
  rfl

@[simp] theorem mul (p q : SP n) (x : Vec n) : (p*q).value x = p.value x*q.value x := by
  change (collectTerms (p.terms.flatMap fun a =>
    q.terms.map fun b => (a.1+b.1,a.2*b.2))).value x = _
  rw [collected,sum_flat]
  simp only [List.map_map,Function.comp_def,eval_mul,List.sum_map_mul_left,List.sum_map_mul_right]
  rfl

@[simp] theorem byInt (k : ℤ) (p : SP n) (x : Vec n) :
    (SP.byInt k p).value x = (k:ℝ)*p.value x := by
  simp only [SP.byInt,SP.value,List.map_map,Function.comp_def,Int.cast_mul,mul_assoc,List.sum_map_mul_left]

@[simp] theorem neg (p : SP n) (x : Vec n) : (-p).value x = -p.value x := by
  change (SP.byInt (-1) p).value x = _
  simp only [byInt,Int.cast_neg,Int.cast_one,neg_one_mul]

@[simp] theorem sub (p q : SP n) (x : Vec n) : (p-q).value x = p.value x-q.value x := by
  change (p + -q).value x = _
  rw [add,neg,sub_eq_add_neg]

@[simp] theorem const (k : ℤ) (x : Vec n) : (SP.const k).value x = k := by
  simp [SP.const,SP.value]

@[simp] theorem num (k : ℕ) (x : Vec n) : (OfNat.ofNat k : SP n).value x = k := by
  change (SP.const (k:ℤ)).value x = _
  rw [const,Int.cast_natCast]

@[simp] theorem coord (i : Fin n) (x : Vec n) : (SP.coord i).value x = x i := by
  simp only [SP.coord,SP.value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Int.cast_one,one_mul]
  simpa only [power,eq_comm (a := i)] using power_one x i

theorem linear (s : Simplex n) (f : HVec n) (x : Vec n) :
    (linearSP s f).value x = ∑ j, x j * (hdProd f (s j):ℝ) := by
  rw [linearSP,collected,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  simp only [Function.comp_apply,eval,power_one,mul_comm]

theorem atoms (x : HVec n) (i : Fin n) : (hdProd (atom i) x:ℝ) = x i := by
  rw [Poly.hdot]
  simp [dotProduct,atom]

theorem input (s : Simplex n) (i) (x : Vec n) :
    (inputs s i).value x = ∑ j, x j*(s j i:ℝ) := by
  simp only [inputs,linear,atoms]

theorem nonneg (h : p.nonneg = true) (hx : ∀ i, 0 ≤ x i) : 0 ≤ p.value x := by
  refine List.sum_nonneg ?_
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  have hh : 0 ≤ a.2 := of_decide_eq_true (List.all_eq_true.mp h a ha)
  exact mul_nonneg (by exact_mod_cast hh) (Finset.prod_nonneg (fun i _ => pow_nonneg (hx i) _))

