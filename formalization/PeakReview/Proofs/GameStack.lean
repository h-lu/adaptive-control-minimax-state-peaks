module

public import PeakReview.Proofs.GameLeaf

/-! Uniform compilation of the alternating game, with existential actions outside universal successors. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Logic

open Attainable Attainable.QE

def push (n : ℕ) (s : Stack) : Stack :=
  (shift (n+n) s.1,shift (n+n) s.2.1,blockVars n,
   s.2.2.2.1.map (slide (n+n)) ++ [(move (n+n) s.2.2.1,difference n)],
   s.2.2.2.2.map (move (n+n)) ++ [blockVars n])

def quant (n : ℕ) (d : DNF) := exN n (allN n d)

def compileGame (n T : ℕ) (s : Stack) : DNF :=
  (quant n)^[T] (leaf n ((push n)^[T] s))

def test (n T : ℕ) (p q : Poly) : DNF :=
  andD (andD (leD [] p) (leD [] q)) (compileGame n T (p,q,[],[],[]))

@[fun_prop] theorem pr_push : Primrec (fun p : ℕ × Stack => push p.1 p.2) := by
  unfold push;fun_prop
@[fun_prop] theorem pr_quant : Primrec (fun p : ℕ × DNF => quant p.1 p.2) := by
  unfold quant;fun_prop
@[fun_prop] theorem pr_compile :
    Primrec (fun p : ℕ × ℕ × Stack => compileGame p.1 p.2.1 p.2.2) := by
  unfold compileGame;fun_prop
@[fun_prop] theorem pr_test :
    Primrec (fun p : ℕ × ℕ × Poly × Poly => test p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold test;fun_prop

theorem push_length (u z : Vec n) : (List.ofFn z ++ List.ofFn u).length = n+n := by simp

theorem play_push (T : ℕ) (s : Stack) (u z : Vec n) (y : List ℝ) :
    play n T (push n s) (List.ofFn z ++ (List.ofFn u ++ y)) ↔
    game (polyValue s.1 y) (polyValue s.2.1 y) n T z
      (s.2.2.2.1.map (ob n y) ++ [⟨vec n y s.2.2.1,z-u⟩])
      (s.2.2.2.2.map (vec n y) ++ [z]) := by
  have hl := push_length u z
  simp only [←List.append_assoc,play,push,val_shift hl,List.map_append,List.map_map,
    Function.comp_def,List.map_singleton,ob_slide hl,vec_move hl]
  simp only [ob,vec_move hl]
  simp only [List.append_assoc,vec_block,vec_difference]
  rfl

theorem sat_compile (n T : ℕ) (s : Stack) (y : List ℝ) (h : 0 ≤ polyValue s.2.1 y) :
    Sat y (compileGame n T s) ↔ play n T s y := by
  induction T generalizing s y with
  | zero => exact sat_leaf n s y h
  | succ T ih =>
    have he : compileGame n (T+1) s = quant n (compileGame n T (push n s)) := by
      rw [compileGame,Function.iterate_succ_apply',Function.iterate_succ_apply,compileGame]
    rw [he,quant,ex_vec,play,game]
    apply exists_congr
    intro u
    rw [all_vec]
    apply forall_congr'
    intro z
    refine (ih _ _ ?_).trans (play_push T s u z y)
    rw [←List.append_assoc]
    change 0 ≤ polyValue (shift (n+n) s.2.1) _
    rw [val_shift (push_length u z)]
    exact h

theorem sat_test (n T : ℕ) (p q : Poly) (y : List ℝ) :
    Sat y (test n T p q) ↔
    0 ≤ polyValue p y ∧ 0 ≤ polyValue q y ∧ game (polyValue p y) (polyValue q y) n T 0 [] [] := by
  simp only [test,sat_and,sat_le,val_nil,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  rw [sat_compile _ _ _ _ h,play]
  have he : vec n y [] = 0 := by ext;simp [vec]
  rw [he]
  rfl

