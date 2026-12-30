module

public import PeakReview.Proofs.Graph

/-! Clearing rational denominators in the two free variables of the finite game. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Logic

open Attainable Attainable.QE SignType

abbrev Mon := ℤ × ℕ × ℕ

def mon (z : ℤ) (l : List ℕ) : Mon :=
  l.foldr (fun i r =>
    if i = 0 then (r.1,r.2.1+1,r.2.2)
    else if i = 1 then (r.1,r.2.1,r.2.2+1)
    else (0,0,0)) (z,0,0)

def timesB (d : ℕ) (p : Bivariate) : Bivariate := p.map fun t => (d * t.1,t.2)

def clearB (p : Poly) : ℕ × Bivariate :=
  p.foldr (fun t r =>
    (den t.1 * r.1,mon (r.1 * t.1.1) t.2 :: timesB (den t.1) r.2)) (1,[])

@[fun_prop] theorem pr_mon : Primrec (fun t : ℤ × List ℕ => mon t.1 t.2) := by
  unfold mon;fun_prop
@[fun_prop] theorem pr_timesB : Primrec (fun t : ℕ × Bivariate => timesB t.1 t.2) := by
  unfold timesB;fun_prop
@[fun_prop] theorem pr_clearB : Primrec clearB := by unfold clearB;fun_prop

theorem eval_cons (m : Mon) (l : Bivariate) (x y : ℝ) : evaluate (m::l) x y =
    (m.1 : ℝ) * x^m.2.1 * y^m.2.2 + evaluate l x y := by simp [evaluate]

theorem eval_mon (z : ℤ) (l : List ℕ) (x y : ℝ) :
    ((mon z l).1 : ℝ) * x^(mon z l).2.1 * y^(mon z l).2.2 =
    (z : ℝ) * (l.map fun i => [x,y].getD i 0).prod := by
  induction l with
  | nil => simp [mon]
  | cons i l ih =>
    have h : mon z (i::l) =
        if i = 0 then ((mon z l).1,(mon z l).2.1+1,(mon z l).2.2)
        else if i = 1 then ((mon z l).1,(mon z l).2.1,(mon z l).2.2+1)
        else (0,0,0) := rfl
    rw [h,List.map_cons,List.prod_cons,mul_left_comm (z : ℝ),←ih]
    rcases i with _|_|i <;> simp [pow_succ] <;> ring

theorem eval_timesB (d : ℕ) (l : Bivariate) (x y : ℝ) :
    evaluate (timesB d l) x y = d * evaluate l x y := by
  induction l with
  | nil => simp [timesB,evaluate]
  | cons t l ih =>
    rw [timesB,List.map_cons,eval_cons,eval_cons,←timesB,ih]
    push_cast
    ring

theorem clear_pos (p : Poly) : 0 < (clearB p).1 := by
  induction p with
  | nil => exact Nat.one_pos
  | cons t p ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem eval_clearB (p : Poly) (x y : ℝ) :
    evaluate (clearB p).2 x y = (clearB p).1 * polyValue p [x,y] := by
  induction p with
  | nil => simp [clearB,evaluate]
  | cons t p ih =>
    have h : clearB (t::p) = (den t.1 * (clearB p).1,
        mon ((clearB p).1 * t.1.1) t.2 :: timesB (den t.1) (clearB p).2) := rfl
    rw [h,eval_cons,eval_mon,eval_timesB,ih,val_cons,rat_den]
    push_cast
    have hd : 0 < (den t.1 : ℝ) := by exact_mod_cast Nat.succ_pos _
    field_simp


theorem clear_nonneg (p : Poly) (x y : ℝ) :
    0 ≤ evaluate (clearB p).2 x y ↔ 0 ≤ polyValue p [x,y] := by
  rw [eval_clearB,mul_nonneg_iff_of_pos_left (by exact_mod_cast clear_pos p)]

def tags (t : Poly × ℤ) : List (Bool × Bivariate) :=
  if t.2 = 0 then [(true,(clearB t.1).2),(true,(clearB (negS t.1)).2)]
  else if t.2 = 1 then [(false,(clearB (negS t.1)).2)]
  else if t.2 = -1 then [(false,(clearB t.1).2)]
  else [(false,[])]

def translate (d : DNF) : SignFormula := d.map fun g => g.flatMap tags

@[fun_prop] theorem pr_tags : Primrec tags := by unfold tags;fun_prop
@[fun_prop] theorem pr_translate : Primrec translate := by unfold translate;fun_prop

theorem tags_iff (t : Poly × ℤ) (x y : ℝ) :
    (∀ p ∈ tags t, (p.1 = true ↔ 0 ≤ evaluate p.2 x y)) ↔
      (SignType.sign (polyValue t.1 [x,y]) : ℤ) = t.2 := by
  rcases lt_trichotomy (polyValue t.1 [x,y]) 0 with h|h|h
  · rw [sign_neg h]
    unfold tags
    split_ifs <;> simp [clear_nonneg,h.le,h.not_ge,show evaluate [] x y = 0 by rfl] <;> omega
  · rw [h,sign_zero]
    unfold tags
    split_ifs <;> simp [clear_nonneg,h,show evaluate [] x y = 0 by rfl] <;> omega
  · rw [sign_pos h]
    unfold tags
    split_ifs <;> simp [clear_nonneg,h.le,h.not_ge,show evaluate [] x y = 0 by rfl] <;> omega

theorem holds_iff (d : DNF) (x y : ℝ) : holds (translate d) x y ↔ Sat [x,y] d := by
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hs
    exact ⟨g,hg,fun t ht => (tags_iff t x y).mp (fun p hp => h p
      (List.mem_flatMap.mpr ⟨t,ht,hp⟩))⟩
  rintro ⟨g,hg,h⟩
  refine ⟨_,List.mem_map_of_mem hg,fun p hp => ?_⟩
  obtain ⟨t,ht,hp⟩ := List.mem_flatMap.mp hp
  exact (tags_iff t x y).mpr (h t ht) p hp

theorem eliminate : Claim.eliminate := by
  refine ⟨fun t => translate (test t.1 t.2 (varS 0) (varS 1)),
    fun t => translate (graph t.1 t.2 (varS 0) (varS 1)),
    Primrec.to_comp (by fun_prop),Primrec.to_comp (by fun_prop),?_⟩
  intro n hn T D L
  rw [holds_iff,holds_iff,sat_test,sat_graph hn]
  simp only [val_var,List.getD_cons_zero,List.getD_cons_succ,val]
  exact ⟨trivial,and_congr_right fun hd => (and_iff_right (V_finite hn T hd.le)).symm⟩

