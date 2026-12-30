module

public import PeakReview.Proofs.FormulaVec

/-! A single terminal feasibility test. Each row is chosen once for the entire list of observations. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Logic

open Attainable Attainable.QE

def dotCode (n : ℕ) (v : PV) : Poly :=
  sumS ((List.range n).map fun j => mulS (varS j) (shift n (v.getD j [])))

def possible (n : ℕ) (p : Poly) (o : List PO) (i : ℕ) : DNF :=
  exN n (andD (everyD (List.range n) fun j => absD (varS j) (shift n p))
    (everyD o fun r => absD (subS (dotCode n r.1) (shift n (r.2.getD i []))) (constS (1,0))))

def safe (n : ℕ) (q : Poly) (u : PV) : DNF :=
  everyD (List.range n) fun i => absD (u.getD i []) q

abbrev Stack := Poly × Poly × PV × List PO × List PV

def leaf (n : ℕ) (s : Stack) : DNF :=
  impD (everyD (List.range n) (possible n s.1 s.2.2.2.1))
    (everyD s.2.2.2.2 (safe n s.2.1))

@[fun_prop] theorem pr_dotCode : Primrec (fun p : ℕ × PV => dotCode p.1 p.2) := by
  unfold dotCode;fun_prop
@[fun_prop] theorem pr_possible :
    Primrec (fun p : ℕ × Poly × List PO × ℕ => possible p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold possible;fun_prop
@[fun_prop] theorem pr_safe : Primrec (fun p : ℕ × Poly × PV => safe p.1 p.2.1 p.2.2) := by
  unfold safe;fun_prop
@[fun_prop] theorem pr_leaf : Primrec (fun p : ℕ × Stack => leaf p.1 p.2) := by
  unfold leaf;fun_prop

theorem dot_value (a : Vec n) (y : List ℝ) (v : PV) :
    polyValue (dotCode n v) (List.ofFn a ++ y) = a ⬝ᵥ vec n y v := by
  simp only [dotCode,val_sum,List.map_map,Function.comp_def,val_mul,
    val_shift (List.length_ofFn (f := a)),range_sum,val_head]
  rfl

theorem sat_possible (n : ℕ) (p : Poly) (o : List PO) (i : Fin n) (y : List ℝ) :
    Sat y (possible n p o i.val) ↔
    (posterior (prior n (polyValue p y)) (o.map (ob n y)) i).Nonempty := by
  rw [possible,ex_vec]
  apply exists_congr
  intro a
  rw [sat_and,every_vec,sat_every]
  simp only [sat_abs,val_const,val_sub,val_head,val_shift (List.length_ofFn (f := a)),
    dot_value,posterior,prior,box,Set.mem_ofPred_eq,List.forall_mem_map,ob]
  simp only [rat,Int.cast_one,Nat.cast_zero,zero_add,div_one,Rat.cast_one]
  rfl

theorem sat_safe {y : List ℝ} {q : Poly} (h : 0 ≤ polyValue q y) (n : ℕ) (v : PV) :
    Sat y (safe n q v) ↔ ‖vec n y v‖ ≤ polyValue q y := by
  rw [safe,every_vec,norm_iff h]
  simp only [sat_abs,vec]

def play (n T : ℕ) (s : Stack) (y : List ℝ) :=
  game (polyValue s.1 y) (polyValue s.2.1 y) n T
    (vec n y s.2.2.1) (s.2.2.2.1.map (ob n y)) (s.2.2.2.2.map (vec n y))

theorem sat_leaf (n : ℕ) (s : Stack) (y : List ℝ) (h : 0 ≤ polyValue s.2.1 y) :
    Sat y (leaf n s) ↔ play n 0 s y := by
  rw [leaf,sat_imp,every_vec,sat_every,play,game]
  simp only [sat_possible,sat_safe h,List.forall_mem_map]
  constructor
  · exact fun h _ ha => h (pop_of_fits ha)
  intro h hp
  obtain ⟨A,ha⟩ := exists_fits hp
  exact h A ha

