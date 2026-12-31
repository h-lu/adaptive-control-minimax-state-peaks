module

public import PeakReview.Proofs.FastHigh

/-!
A packed certificate only chooses which coordinate to bisect and which
sufficient test to try. Every leaf must pass its test. Each bisection
retains both closed halves, with the common face in both children.
-/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.CorrectionProof

open FastBox

variable {n : ℕ}

inductive Covered (test : ℕ → Rect (n+1) → Bool) : Rect (n+1) → Prop where
  | close {c tag} (h : test tag c = true) : Covered test c
  | split_box {c} (i : Fin (n+1))
      (hl : Covered test (left i c)) (hr : Covered test (right i c)) : Covered test c

open Covered

variable {test : ℕ → Rect (n+1) → Bool} {c : Rect (n+1)}

def axis (n tag : ℕ) : Fin (n+1) :=
  ⟨Nat.mod tag (Nat.succ n), Nat.mod_lt _ (Nat.succ_pos _)⟩

def command (bits offset : ℕ) := Nat.land (Nat.shiftRight bits offset) 31

/-- Preorder, five low bits first. An axis requests two recursive checks.
At depth zero even an axis code must pass a real leaf test. A failed
test returns zero, which cannot be the end cursor of a successful tree. -/
def trace (test : ℕ → Rect (n+1) → Bool) (bits : ℕ) :
    ℕ → Rect (n+1) → ℕ → ℕ
  | 0, c, i => bif test (command bits i) c then Nat.add i 5 else 0
  | k+1, c, i =>
    let tag := command bits i
    bif Nat.blt tag (Nat.succ n) then
      let a := axis n tag
      let j := trace test bits k (left a c) (Nat.add i 5)
      bif Nat.beq j 0 then 0 else trace test bits k (right a c) j
    else bif test tag c then Nat.add i 5 else 0

theorem trace_ok {bits k i : ℕ} (h : trace test bits k c i ≠ 0) : Covered test c := by
  induction k generalizing c i with
  | zero =>
    rw [trace] at h
    cases he : test (command bits i) c with
    | true => exact close he
    | false => rw [he] at h; exact (h rfl).elim
  | succ k ih =>
    rw [trace] at h
    cases he : Nat.blt (command bits i) (Nat.succ n) with
    | false =>
      simp only [he, Bool.cond_false] at h
      cases hv : test (command bits i) c with
      | true => exact close hv
      | false => rw [hv] at h; exact (h rfl).elim
    | true =>
      simp only [he, Bool.cond_true] at h
      let a := axis n (command bits i)
      have hl : trace test bits k (left a c) (Nat.add i 5) ≠ 0 := by
        intro hf
        rw [hf] at h
        exact h rfl
      refine split_box a (ih hl) (ih (i := trace test bits k (left a c) (Nat.add i 5)) ?_)
      simpa [hl, a] using h

structure Job (n : ℕ) where
  test : ℕ → Rect (n+1) → Bool
  box : Rect (n+1)

namespace Job

variable (job : Job n)

def ok : Prop := Covered job.test job.box

def l (i : Fin (n+1)) : Job n := ⟨job.test, left i job.box⟩
def r (i : Fin (n+1)) : Job n := ⟨job.test, right i job.box⟩

theorem join (i : Fin (n+1)) (hl : (job.l i).ok) (hr : (job.r i).ok) : job.ok :=
  split_box i hl hr

def run (k bits : ℕ) : ℕ := trace job.test bits k job.box 0

theorem checked (k bits : ℕ) (h : job.run k bits ≠ 0) : job.ok := trace_ok h

end Job

def extended : Job 4 := ⟨fun _ => Direct.bottom true, bot true⟩

end StatePeaks.Proof.CorrectionProof
