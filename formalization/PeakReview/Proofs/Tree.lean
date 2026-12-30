module

public import Statement

/-! Universal conservation and exact sharding with absolute depth budgets. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Check

theorem treeSound : Claim.treeSound := by
  intro α step bad h k
  induction k with
  | zero =>
    intro c hc hb
    have he := h c hb
    cases hs : step c <;> simp [verifyTree,hs] at hc he
  | succ k ih =>
    intro c hc hb
    have he := h c hb
    cases hs : step c with
    | close => simp [hs] at he
    | fail => simp [verifyTree,hs] at hc
    | branch l r =>
      simp only [verifyTree,hs,Bool.and_eq_true] at hc
      rw [hs] at he
      exact Or.elim he (ih l hc.1) (ih r hc.2)

theorem sharding : Claim.sharding := by
  intro α step b
  induction b with
  | zero => intro k c;simp [frontier]
  | succ b ih =>
    intro k c
    cases k with
    | zero => cases hs : step c <;> simp [verifyTree,frontier,hs]
    | succ k =>
      cases hs : step c with
      | close => simp [verifyTree,frontier,hs]
      | fail => simp [verifyTree,frontier,hs]
      | branch l r =>
        simp only [verifyTree,hs,Bool.and_eq_true,frontier,ih k l,ih k r]
        cases hl : frontier step b k l <;> cases hr : frontier step b k r <;>
          simp [List.mem_append,or_imp,forall_and]

theorem floor_bounds (p d : ℤ) (hd : 0 < d) : (p/d)*d ≤ p ∧ p < (p/d+1)*d := by
  have he := Int.emod_add_ediv_mul p d
  constructor <;> linarith [Int.emod_nonneg p hd.ne',Int.emod_lt_of_pos p hd]

theorem outward : Claim.outward := by
  intro p d hd
  obtain ⟨hl,hu⟩ := floor_bounds p d hd
  obtain ⟨hm,hn⟩ := floor_bounds (-p) d hd
  exact ⟨hl,hu,by unfold roundUp;linarith,by unfold roundUp;linarith⟩

