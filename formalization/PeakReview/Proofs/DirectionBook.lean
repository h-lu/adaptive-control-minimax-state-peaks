module

public import PeakReview.Proofs.DirectionRows

/-! Starting bounds and a redundant inequality for absorbing coefficient rounding in rational witnesses. Verification uses the full inequalities, with no tolerance on the certificate itself. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Dual

namespace Directions

open Quad
local infixl:71 " ⋄ " => Quad.prod


def lo (c : Case) : ℕ → ℕ
  | 1 => bif c.majorZ then 16384 else 0
  | 2 => bif c.majorV then 16384 else 0
  | 3 => bif c.majorX then 16384 else 0
  | 6 => 16384
  | 18 => 6144
  | 19 => 1024
  | 20 => 512
  | 28 => 6144
  | 29 => 1024
  | _ => 0

def hi (c : Case) : ℕ → ℕ
  | 1 => bif c.majorZ then 32768 else 16384
  | 2 => bif c.majorV then 32768 else 16384
  | 3 => bif c.majorX then 32768 else 16384
  | 6 | 30 => 24576
  | 7 | 12 | 13 | 18 => bif c.later then 24608 else 32768
  | 8 | 9 | 14 | 15 => 24608
  | 19 => bif c.later then 24576 else 12288
  | 21 | 22 => 65568
  | 23 | 24 => 57376
  | 28 => 131136
  | 29 => 114752
  | _ => 32768

def seed (c : Case) : Box := fun e => bif up e then hi c (idx e) else lo c (idx e)

def extent (p : Point) (c : Case) : Prop :=
  ∀ i, i < 32 → (lo c i:ℝ) ≤ scale*p i ∧ scale*p i ≤ hi c i

theorem inside {p : Point} {c : Case} (h : extent p c) : Inside p (seed c) := by
  intro e he
  obtain ⟨h₁,h₂⟩ := h _ (index_lt he)
  unfold delta seed
  cases up e
  · exact sub_nonneg.mpr h₁
  exact neg_nonneg.mpr (sub_nonpos.mpr h₂)

theorem max_coord (c : Case) : ∀ i : Fin 32, hi c i.val ≤ 5*scale := by
  intro i
  fin_cases i <;> norm_num [hi,scale,Bool.cond_eq_ite] <;> split <;> norm_num

def allVars : ℕ → Lin
  | 0 => 0 • o
  | i+1 => allVars i + Lin.var (i+1)

def buffer := line (32768 • o - allVars 31) - (allVars 31) ⋄ (allVars 31)

theorem allVars_bound {p : Point} {c : Case} (hp : Proper p) (he : extent p c)
    (k : ℕ) (hk : k < 32) :
    0 ≤ (allVars k).val p ∧ (allVars k).val p ≤ 5*(k:ℝ) := by
  induction k with
  | zero =>
    change 0 ≤ ((0:ℕ):ℝ) * _ ∧ ((0:ℕ):ℝ) * _ ≤ _
    simp
  | succ k ih =>
    have ht := ih (by omega)
    have hv := (he (k+1) hk).2.trans (Nat.cast_le (α := ℝ) |>.mpr (max_coord c ⟨k+1,hk⟩))
    have hl := hp.nonneg (k+1)
    change 0 ≤ (allVars k).val p+p ((k+1)%32) ∧ (allVars k).val p+p ((k+1)%32) ≤ _
    rw [Nat.mod_eq_of_lt hk]
    norm_num [scale] at hv ⊢
    constructor <;> linarith

theorem buffer_valid {p : Point} {c : Case} (hp : Proper p) (he : extent p c) :
    0 ≤ buffer.val p := by
  have hh := allVars_bound hp he 31 (by decide)
  change 0 ≤ ((32768:ℕ):ℝ)*p (0%32) - (allVars 31).val p -
    (allVars 31).val p * (allVars 31).val p
  norm_num [hp.one] at hh ⊢
  nlinarith

def table (c : Case) := buffer :: rows c

def rejects (c : Case) : Prop := ∀ p : Point, Proper p → extent p c → Satisfies p (rows c) → False

theorem checked (c : Case) (a : Plan) (he : run (pick (table c)) a (seed c)) : rejects c := by
  intro p hp hb hg
  apply infeasible hp _ (inside hb) he
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact buffer_valid hp hb
  exact hg t ht

