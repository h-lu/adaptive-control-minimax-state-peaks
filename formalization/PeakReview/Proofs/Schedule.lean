module

public import PeakReview.Proofs.FractionRoots

/-! Descendants of a fixed original rectangle at equal depth have identical widths and split axes. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace FastBox

def left (a : Fin n) (c : Rect n) : Rect n :=
  fun j => bif Nat.beq j.val a.val then (c a).first else c j

def right (a : Fin n) (c : Rect n) : Rect n :=
  fun j => bif Nat.beq j.val a.val then (c a).second else c j

theorem left_eq (a : Fin n) (c : Rect n) : left a c = Function.update c a (c a).first := by
  funext j
  by_cases h : j = a
  · subst j; simp [left]
  have hv : j.val ≠ a.val := mt Fin.ext h
  simp [left,Function.update_of_ne h,hv]

theorem right_eq (a : Fin n) (c : Rect n) : right a c = Function.update c a (c a).second := by
  funext j
  by_cases h : j = a
  · subst j; simp [right]
  have hv : j.val ≠ a.val := mt Fin.ext h
  simp [right,Function.update_of_ne h,hv]

def widths (c : Rect n) : Fin n → ℚ :=
  fun i => (read c i).hi-(read c i).lo

theorem widths_left (c : Rect (n+1)) (a : Fin (n+1)) :
    widths (left a c) = Function.update (widths c) a (widths c a/2) := by
  funext j
  rw [left_eq]
  unfold widths
  rw [update_at,Span.cut_first]
  by_cases h : j = a
  · subst j
    simp only [Function.update_self,read]
    ring
  simp [h]

theorem widths_right (c : Rect (n+1)) (a : Fin (n+1)) :
    widths (right a c) = Function.update (widths c) a (widths c a/2) := by
  funext j
  rw [right_eq]
  unfold widths
  rw [update_at,Span.cut_second]
  by_cases h : j = a
  · subst j
    simp only [Function.update_self,read]
    ring
  simp [h]

theorem pos_iff (c : Rect (n+1)) (a : Fin (n+1)) :
    0 < widths c a ↔ (c a).l < (c a).h := by
  simp only [widths,read,Span.rat,Span.lo,Span.hi,Fr.val,Nat.cast_zero,sub_zero,sub_pos]
  rw [div_lt_div_iff_of_pos_right (by exact_mod_cast (c a).pos)]
  exact_mod_cast Iff.rfl

variable (w : Weights (n+1))

def follows : List (Fin (n+1)) → Rect (n+1) → Bool
  | [], _ => true
  | a::s, r =>
    decide (choose w r = a ∧ (r a).l < (r a).h) && follows s (left a r)

theorem split_eq {r c : Rect (n+1)} {a : Fin (n+1)} {s : List (Fin (n+1))}
    (he : widths r = widths c) (hf : follows w (a::s) r = true) :
    divide w c = .branch (left a c) (right a c) ∧ follows w s (left a r) = true := by
  rw [follows,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨hi,ho⟩,hf⟩ := hf
  have hu : choose w c = a := by
    rw [← hi,choose_eq,choose_eq]
    change (List.finRange (n+1)).foldl
      (fun i j => if weights w i * widths c i < weights w j * widths c j then j else i) 0 =
      (List.finRange (n+1)).foldl
      (fun i j => if weights w i * widths r i < weights w j * widths r j then j else i) 0
    rw [he]
  rw [← pos_iff,he,pos_iff] at ho
  refine ⟨?_,hf⟩
  simp only [divide,hu,ho,ite_true,left_eq,right_eq]

