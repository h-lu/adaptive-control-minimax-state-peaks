module

public import PeakReview.Proofs.Slide

/-! Identify each boundary hit with an enumerated endpoint and the correct side of k = 0. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Pivot

open Scalar Scalar.Pair

variable {d : Pair} {c : PivotCase} {side : ℤ} {ep : EndCase} {p k a b r u : ℝ}

def whereAt (e : Boundary) (p k : ℝ) :=
  match e with
  | .zero => p = 0
  | .one => p = 1
  | .left => k = -1
  | .right => k = 1
  | .center => k = 0

def label (c : PivotCase) (s : ℤ) (e : Boundary) (v : ℤ) :=
  match e with
  | .zero | .left => v = -1
  | .right => v = 1
  | .one => v = if c = PivotCase.twoMinusS then s else 0
  | .center => c = PivotCase.twoMinusS ∧ v = s

theorem listed {s v : ℤ} {e : Boundary} (h : s = -1 ∨ s = 1)
    (hs : side = -1 ∨ side = 1) (hl : label c side e v) :
    EndCase.mk s e v ∈ endpoints c := by
  apply List.mem_flatMap.mpr
  refine ⟨s,by simpa using h,?_⟩
  cases e <;> by_cases hc : c = PivotCase.twoMinusS <;>
    simp [label,hc] at hl ⊢ <;> rcases hs with rfl|rfl <;> simp_all

theorem EdgeFailure.box (H : EdgeFailure d c side p k) :
    -1 ≤ k ∧ k ≤ 1 ∧ (c = PivotCase.twoMinusS → 0 ≤ (side:ℝ)*k) := by
  obtain ⟨hl,hu⟩ := H.boundary.2.1
  rcases H.dir with rfl|rfl <;> by_cases hc : c = PivotCase.twoMinusS <;>
    norm_num [lower,upper,hc] at hl hu ⊢ <;> exact ⟨by linarith,by first | linarith |
      exact ⟨by linarith,by linarith⟩⟩

theorem EdgeFailure.name (H : EdgeFailure d c side p k) :
    ∃ e v, whereAt e p k ∧ label c side e v ∧ (c = PivotCase.twoMinusS → v = side) := by
  rcases H.boundary.2.2 with he|he|he|he
  · refine ⟨.zero,-1,he,rfl,?_⟩
    intro hc
    have h₁ := H.box.2.2 hc
    have hr := H.relation
    rw [he,mul_zero] at hr
    rcases H.dir with h|h
    · exact h.symm
    rw [h,Int.cast_one,one_mul] at h₁
    linarith [H.data.a.1,mul_nonneg H.data.b.1.le h₁]
  · exact ⟨.one,if c = PivotCase.twoMinusS then side else 0,he,rfl,fun h => ite_eq_left h⟩
  · rw [lower] at he
    split at he
    · next h => exact ⟨.center,side,he,⟨h.1,rfl⟩,fun _ => rfl⟩
    next h =>
      refine ⟨.left,-1,he,rfl,?_⟩
      intro hc
      rcases H.dir with hs|hs
      · exact hs.symm
      exact (h ⟨hc,by omega⟩).elim
  rw [upper] at he
  split at he
  · next h => exact ⟨.center,side,he,⟨h.1,rfl⟩,fun _ => rfl⟩
  next h =>
    refine ⟨.right,1,he,rfl,?_⟩
    intro hc
    rcases H.dir with hs|hs
    · exact (h ⟨hc,by omega⟩).elim
    exact hs.symm

