module

public import PeakReview.Proofs.Grid

/-! A cut budget for a weighted maximum-width pivot. Half-open endpoint conventions are unnecessary for this estimate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Depth

open Check


def length (x : ZI) := x.hi-x.lo
def cost (w : Fin n → ℤ) (c : Cell n) (i : Fin n) := w i * length (c i)
def narrow (w : Fin n → ℤ) (T : ℤ) (c : Cell n) : Prop := ∀ i, cost w c i ≤ T

def budget (w : Fin n → ℤ) (T : ℤ) (k : ℕ) (c : Cell n) : Prop :=
  ∃ u : Fin n → ℕ, (∑ i, u i) ≤ k ∧
    ∀ i, length (c i) ≤ T / w i * (2:ℤ)^(u i)

theorem largest {α : Type} (f : α → ℤ) (xs : List α) (a : α) :
    let b := xs.foldl (fun i j => if f i < f j then j else i) a
    f a ≤ f b ∧ ∀ i ∈ xs, f i ≤ f b := by
  induction xs generalizing a with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons j t ih =>
    dsimp only [List.foldl_cons]
    let s := if f a < f j then j else a
    have ha : f a ≤ f s := by unfold s; split <;> omega
    have hj : f j ≤ f s := by unfold s; split <;> omega
    refine ⟨ha.trans (ih s).1,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hj.trans (ih s).1
    exact (ih s).2 i hi

theorem best (w : Fin (n+1) → ℤ) (c : Cell (n+1)) (i : Fin (n+1)) :
    cost w c i ≤ cost w c (pivotI w c) :=
  (largest (cost w c) (List.finRange (n+1)) 0).2 i (List.mem_finRange i)

variable {w : Fin n → ℤ} {T : ℤ} {k : ℕ} {c t : Cell n}

theorem budget.reduce (h : budget w T k c) (hs : subcell c t) : budget w T k t := by
  obtain ⟨u,h₁,h₂⟩ := h
  exact ⟨u,h₁,fun i => le_trans (sub_le_sub (hs i).2.2 (hs i).1) (h₂ i)⟩

theorem narrow.budget (hw : ∀ i, 0 < w i) (h : narrow w T c) (k : ℕ) : budget w T k c := by
  refine ⟨fun _ => 0,by simp,fun i => ?_⟩
  rw [pow_zero,mul_one,Int.le_ediv_iff_mul_le (hw i),mul_comm]
  exact h i

theorem budget.zero (hw : ∀ i, 0 < w i) (h : budget w T 0 c) : narrow w T c := by
  obtain ⟨u,hu,hc⟩ := h
  intro i
  have hi : u i ≤ ∑ j, u j := Finset.single_le_sum (by intros; omega) (Finset.mem_univ i)
  have hi' := hc i
  rw [show u i = 0 by omega,pow_zero,mul_one,Int.le_ediv_iff_mul_le (hw i),mul_comm] at hi'
  exact hi'

theorem budget.drop (hw : ∀ i, 0 < w i) (h : budget w T (k+1) c)
    (hs : subcell c t) (j : Fin n)
    (hmax : ∀ i, cost w c i ≤ cost w c j)
    (hsmall : 2*length (t j) ≤ length (c j)+1) : budget w T k t := by
  by_cases hn : cost w c j ≤ T
  · exact (narrow.budget hw (fun i => (hmax i).trans hn) k).reduce hs
  obtain ⟨u,hu,hc⟩ := h
  have hj : 0 < u j := by
    by_contra! hl
    have h₀ := hc j
    rw [show u j = 0 by omega,pow_zero,mul_one,Int.le_ediv_iff_mul_le (hw j),mul_comm] at h₀
    exact hn h₀
  let v := Function.update u j (u j - 1)
  refine ⟨v,?_,fun i => ?_⟩
  · have he : ∑ i ∈ Finset.univ.erase j, v i = ∑ i ∈ Finset.univ.erase j, u i := by
      exact Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hu ⊢
    rw [he,show v j = u j-1 by simp [v]]
    omega
  by_cases hi : i = j
  · subst i
    have he : (2:ℤ)^u j = 2^v j * 2 := by rw [← pow_succ,show v j + 1 = u j by simp [v]; omega]
    have hv := hc j
    rw [he,← mul_assoc] at hv
    omega
  rw [show v i = u i from Function.update_of_ne hi _ _]
  exact le_trans (sub_le_sub (hs i).2.2 (hs i).1) (hc i)

