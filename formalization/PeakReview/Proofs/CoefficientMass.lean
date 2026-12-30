module

public import PeakReview.Proofs.TermSupport
public import PeakReview.Proofs.Expand

/-! Bounds on the sum of absolute coefficients through arithmetic and the cube transformation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

def mass {α : Type} (l : List (α × ℤ)) := (l.map fun a => a.2.natAbs).sum

theorem mass_filter {α : Type} (l : List (α × ℤ)) (f : α × ℤ → Bool) :
    mass (l.filter f) ≤ mass l := by
  induction l with
  | nil => exact le_rfl
  | cons a t ih =>
    cases h : f a
    · simpa [mass,h] using ih.trans (Nat.le_add_left (mass t) a.2.natAbs)
    simpa [mass,h] using ih

theorem mass_gather (l : List Entry) (a : Entry) :
    mass (gather l a) ≤ mass l + a.2.natAbs := by
  cases l with
  | nil => simp [mass,gather]
  | cons b t =>
    dsimp only [gather]
    split
    · simp only [mass,List.map_cons,List.sum_cons]
      omega
    simp [mass,add_comm]

theorem mass_gathered (l r : List Entry) :
    mass (l.foldl gather r) ≤ mass r + mass l := by
  induction l generalizing r with
  | nil => simp [mass]
  | cons a l ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ((Nat.add_le_add_right (mass_gather r a) _).trans ?_)
    simp [mass,add_assoc]

theorem mass_collect (l : List (TermZ n)) : mass (collectTerms l).terms ≤ mass l := by
  change mass ((done l).map (decode (n := n))) ≤ _
  have hd : mass ((done l).map (decode (n := n))) = mass (done l) := by
    simp [mass,Function.comp_def,decode]
  rw [hd,done]
  refine (mass_filter ..).trans ((mass_gathered ..).trans ?_)
  have hh : mass ((entries l).mergeSort before) = mass (entries l) :=
    ((List.mergeSort_perm _ _).map _).sum_eq
  rw [show mass ([]:List Entry) = 0 by rfl,zero_add,hh]
  simpa only [entries,mass,List.map_map,Function.comp_def] using
    mass_filter l (fun a => a.2 != 0)

theorem mass_add (p q : SP n) : mass (p+q).terms ≤ mass p.terms + mass q.terms := by
  refine (mass_collect (p.terms ++ q.terms)).trans ?_
  simp [mass]

theorem mass_byInt (c : ℤ) (p : SP n) : mass (SP.byInt c p).terms = c.natAbs * mass p.terms := by
  simp only [SP.byInt,mass,List.map_map,Function.comp_def,Int.natAbs_mul,List.sum_map_mul_left]

theorem mass_neg (p : SP n) : mass (-p).terms = mass p.terms := by
  change mass (SP.byInt (-1) p).terms = _
  simpa using mass_byInt (-1) p

theorem mass_sub (p q : SP n) : mass (p-q).terms ≤ mass p.terms + mass q.terms := by
  rw [←mass_neg q]
  exact mass_add p (-q)

theorem mass_flat {α β : Type} (l : List α) (f : α → List (β × ℤ)) :
    mass (l.flatMap f) = (l.map fun a => mass (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold mass at ih ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem mass_mul (p q : SP n) : mass (p*q).terms ≤ mass p.terms * mass q.terms := by
  refine (mass_collect (p.terms.flatMap fun a =>
    q.terms.map fun b => (a.1+b.1,a.2*b.2))).trans ?_
  rw [mass_flat]
  simp only [mass,List.map_map,Function.comp_def,Int.natAbs_mul,List.sum_map_mul_left,
    List.sum_map_mul_right,le_refl]

theorem mass_expand (d : ℕ) (j : Fin n) (a : TermZ n) :
    mass (expand d j a) ≤ a.2.natAbs * 2 ^ d := by
  rw [mass,expand,List.map_map,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp only [Function.comp_apply,Int.natAbs_mul,Int.natAbs_natCast,←Finset.mul_sum,
    Nat.sum_range_choose]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))

theorem mass_step (p : SP n) (j : Fin n) :
    mass (p.bernsteinStep j).terms ≤ mass p.terms * 2 ^ deg j p.terms 0 := by
  refine (mass_collect (p.terms.flatMap (expand (deg j p.terms 0) j))).trans ?_
  rw [mass_flat,mass,←List.sum_map_mul_right]
  exact List.sum_le_sum fun a _ => mass_expand ..
