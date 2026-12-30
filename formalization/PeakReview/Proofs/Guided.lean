module

public import PeakReview.Proofs.Schedule

/-! A split instruction requires both children. A leaf instruction requires the original local test on its box. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace FastBox

variable (test : Rect n → Bool)

def covered : List (Fin n) → Rect n → Prop
  | [], c => test c = true
  | a::s, c => test c = true ∨ (covered s (left a c) ∧ covered s (right a c))

theorem combine {s : List (Fin n)} {c : Rect n} {a : Fin n}
    (hl : covered test s (left a c)) (hr : covered test s (right a c)) :
    covered test (a::s) c := by
  rw [covered]
  exact .inr ⟨hl,hr⟩

theorem stop {s : List (Fin n)} {c : Rect n} (h : test c = true) :
    covered test s c := by
  cases s <;> simp [covered,h]

theorem realize (w : Weights (n+1)) (check : Rect (n+1) → Bool)
    {r c : Rect (n+1)} {s : List (Fin (n+1))} {k : ℕ}
    (he : widths r = widths c) (hf : follows w s r = true) (hk : s.length ≤ k)
    (h : covered check s c) : verifyTree (fun c => action w c check) k c = true := by
  induction s generalizing r c k with
  | nil =>
    rw [covered] at h
    cases k <;> rw [verifyTree,action,ite_eq_left h]
  | cons a s ih =>
    obtain ⟨hd,hs⟩ := split_eq w he hf
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [verifyTree,action]
      by_cases ht : check c = true
      · rw [ite_eq_left ht]
      rw [ite_eq_right ht,hd]
      have hn : s.length ≤ k := Nat.le_of_succ_le_succ hk
      rw [covered] at h
      obtain ⟨hl,hr⟩ := h.resolve_left ht
      exact Bool.and_eq_true_iff.mpr
        ⟨ih (by rw [widths_left,widths_left,he]) hs hn hl,
          ih (by rw [widths_left,widths_right,he]) hs hn hr⟩

/-- Read low-order bits first. Zero is the failure value of the cursor.
A set bit closes a leaf, while an unset bit requests a split. -/
def trace (b : ℕ) : List (Fin n) → Rect n → ℕ → ℕ
  | [], c, i => bif test c then Nat.succ i else 0
  | a::s, c, i =>
    bif Nat.beq (Nat.land (Nat.shiftRight b i) 1) 1 then
      bif test c then Nat.succ i else 0
    else
      let j := trace b s (left a c) (Nat.succ i)
      bif Nat.beq j 0 then 0 else trace b s (right a c) j

theorem trace_ok {s : List (Fin n)} {c : Rect n} {b i : ℕ}
    (ht : trace test b s c i ≠ 0) : covered test s c := by
  induction s generalizing c i with
  | nil =>
    rw [trace] at ht
    cases he : test c with
    | true => exact stop test he
    | false => rw [he] at ht; exact (ht rfl).elim
  | cons a s ih =>
    rw [trace] at ht
    cases he : Nat.beq (Nat.land (Nat.shiftRight b i) 1) 1 with
    | true =>
      rw [he] at ht
      cases hv : test c with
      | true => exact stop test hv
      | false => rw [hv] at ht; exact (ht rfl).elim
    | false =>
      simp only [he,Bool.cond_false] at ht
      have hl : trace test b s (left a c) i.succ ≠ 0 := by
        intro heq
        rw [heq] at ht
        exact ht rfl
      refine combine test (ih hl) (ih (i := trace test b s (left a c) i.succ) ?_)
      simpa [hl] using ht

