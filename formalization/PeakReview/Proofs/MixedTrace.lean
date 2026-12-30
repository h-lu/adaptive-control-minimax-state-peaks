module

public import PeakReview.Proofs.MixedVerify

/-! Preorder instructions are untrusted. A positive return has checked all leaves and all endpoint tests, with one unit of remaining depth spent for every link. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def endNode (i : Fin 12) (c : Six) (j : ℕ) :=
  bif checkHere i c then 0 else Nat.succ j

def trace (i : Fin 12) (b : ℕ) : ℕ → Six → ℕ → ℕ
  | 0,c,j => endNode i c j
  | k+1,c,j =>
    bif Nat.beq (Nat.land (Nat.shiftRight b j) 1) 1 then endNode i c j
    else
      let w := splitHere i c
      bif w.valid then
        let p := trace i b k w.l (Nat.succ j)
        bif Nat.beq p 0 then 0 else trace i b k w.r p
      else 0

theorem end_ok {i : Fin 12} {c : Six} {k j : ℕ} (h : endNode i c j ≠ 0) :
    succeeded i c k := by
  apply close
  unfold endNode at h
  cases hc : checkHere i c
  · rfl
  rw [hc] at h
  exact (h rfl).elim

theorem trace_ok {i : Fin 12} {c : Six} {b k j : ℕ}
    (h : trace i b k c j ≠ 0) : succeeded i c k := by
  induction k generalizing c j with
  | zero => exact end_ok h
  | succ k ih =>
    rw [trace] at h
    simp only [Bool.cond_eq_ite,Nat.beq_eq] at h
    split at h
    · exact end_ok h
    split at h
    next hc =>
      split at h
      · exact (h rfl).elim
      next hp => exact fork i c hc (ih hp) (ih h)
    exact (h rfl).elim

structure Work where
  i : Fin 12
  depth : ℕ
  c : Six

namespace Work

def root (i : Fin 12) : Work := ⟨i,120,source⟩

variable (w : Work)

def ok := succeeded w.i w.c w.depth
def l : Work := ⟨w.i,w.depth-1,(splitHere w.i w.c).l⟩
def r : Work := ⟨w.i,w.depth-1,(splitHere w.i w.c).r⟩

def run (b : ℕ) := trace w.i b w.depth w.c 0
def maySplit := Nat.blt 0 w.depth && (splitHere w.i w.c).valid

theorem checked (b : ℕ) (h : w.run b ≠ 0) : w.ok := trace_ok h

theorem join (h : w.maySplit) (hl : w.l.ok) (hr : w.r.ok) : w.ok := by
  obtain ⟨i,_|k,c⟩ := w
  · contradiction
  exact fork i c (Bool.and_eq_true_iff.mp h).2 hl hr

