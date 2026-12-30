module

public import PeakReview.Proofs.FractionBox

/-! Reduction of a rational parent split to an exact split of nonnegative integer endpoints with shared denominators. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace FastBox

abbrev Weights (n : ℕ) := Fin n → ℕ

variable (w : Weights (n+1)) (c : Rect (n+1))

def weights : Fin (n+1) → ℚ := fun i => w i

def choose : Fin (n+1) :=
  let width := fun i => Fr.lit (w i) * ((c i).hi-(c i).lo)
  (List.finRange (n+1)).foldl (fun i j => if width i < width j then j else i) 0

theorem choose_eq : choose w c = qPivot (weights w) (read c) := by
  simp only [choose,qPivot,weights,read,Span.rat,Fr.lt,Fr.mul,Fr.sub,Fr.lit_val]
  congr 1

def divide : Decision (Rect (n+1)) :=
  let i := choose w c
  if (c i).l < (c i).h then
    .branch (Function.update c i (c i).first) (Function.update c i (c i).second)
  else .fail

theorem update_at (i : Fin (n+1)) (x : Span) :
    read (Function.update c i x) = Function.update (read c) i x.rat := by
  ext j
  by_cases h : j = i
  · subst j; simp [read]
  simp [read,h]

theorem divides {l r : Rect (n+1)} (hd : divide w c = .branch l r) :
    qSplit (weights w) (read c) = .branch (read l) (read r) := by
  simp only [qSplit,← choose_eq,divide] at *
  split at hd
  next h =>
    have ho := (c (choose w c)).ordered h
    change ((read c) (choose w c)).lo < ((read c) (choose w c)).hi at ho
    rw [ite_eq_left (by constructor <;> linarith)]
    injection hd with hl hr
    rw [← hl,← hr,update_at,update_at,Span.cut_first,Span.cut_second]
    rfl
  contradiction

variable (accept : Rect (n+1) → Bool)

def action : Decision (Rect (n+1)) :=
  if accept c then .close else divide w c

theorem transfer {step : QBox (n+1) → Decision (QBox (n+1))}
    (h : ∀ c, step (read c) = if accept c then .close else qSplit (weights w) (read c))
    {k : ℕ} (ht : verifyTree (fun c => action w c accept) k c = true) :
    verifyTree step k (read c) = true := by
  induction k generalizing c with
  | zero =>
    rw [verifyTree,action] at ht
    rw [verifyTree,h]
    by_cases he : accept c = true
    · rw [ite_eq_left he]
    · rw [ite_eq_right he] at ht
      simp only [divide] at ht
      split_ifs at ht
  | succ k ih =>
    rw [verifyTree,action] at ht
    rw [verifyTree,h]
    by_cases he : accept c = true
    · rw [ite_eq_left he]
    · rw [ite_eq_right he] at ht
      rw [ite_eq_right he]
      cases hd : divide w c with
      | fail => rw [hd] at ht; contradiction
      | close => simp only [divide] at hd; split at hd <;> contradiction
      | branch l r =>
        rw [divides w c hd]
        rw [hd] at ht
        obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
        exact Bool.and_eq_true_iff.mpr ⟨ih l hl,ih r hr⟩

