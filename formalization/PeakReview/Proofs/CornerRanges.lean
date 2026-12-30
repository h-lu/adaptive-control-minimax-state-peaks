module

public import PeakReview.Proofs.RowCorners

/-! The exact asymmetric corner ranges of the final row, and the symmetric ranges elsewhere. -/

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

def atH (c : PivotCase) (a b : ℝ) (i : ℤ) :=
  if c = .twoMinusS then (if i < 0 then b-a else 1) else i*(if c.first then 1-a else 1)

def atM (c : PivotCase) (side : ℤ) (b : ℝ) (i : ℤ) :=
  if c = .twoMinusS ∧ 0 < i*side then (0 : ℝ) else i*(if c.first then 1-b else 1)

def atW (c : PivotCase) (u : ℝ) (i : ℤ) :=
  if c = .twoMinusS then (if 0 < i then (0 : ℝ) else -1) else i*(if c.first then 1-u else 1)

def atFree (c : PivotCase) (a : ℝ) (i : ℤ) := (i:ℝ)*(if c.first then 1 else 1-a)

theorem symmetric {x R : ℝ} (h : |x| ≤ R) : covers (fun i : ℤ => (i:ℝ)*R) x := by
  simpa [covers] using abs_le.mp h

theorem Named.ranges (H : Named d c ep p k) :
    covers (atH c d.a d.b) d.h ∧ covers (atM c ep.side d.b) d.m ∧
    covers (atFree c d.a) d.e ∧ covers (atFree c d.b) d.f ∧
    covers (atW c |d.r|) d.w ∧ covers (atFree c |d.r|) d.y := by
  have hl := H.legal
  rw [Legal] at hl
  split at hl
  · next h =>
    have hn : c ≠ .twoMinusS := by rintro rfl;contradiction
    unfold atH atM atFree atW
    simp only [hn,h,ite_true,ite_false,false_and]
    exact ⟨symmetric hl.h,symmetric hl.m,symmetric hl.e,symmetric hl.f,symmetric hl.w,symmetric hl.y⟩
  next h =>
    have hw := hl.w
    rw [swap_r] at hw
    have hf (a) : atFree c a = fun i : ℤ => (i:ℝ)*(1-a) := by ext;simp [atFree,h]
    rw [hf,hf,hf]
    refine ⟨?_,?_,symmetric hl.m,symmetric hl.h,?_,symmetric hw⟩
    · by_cases he : c = .twoMinusS
      · norm_num [covers,atH,he]
        exact ⟨by linarith [(H.limits he).1],(abs_le.mp hl.f).2⟩
      simp only [covers,atH,he,h,ite_false,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul]
      exact abs_le.mp hl.f
    · by_cases he : c = .twoMinusS
      · have hh := (H.limits he).2.1
        have hm : |d.m| ≤ 1 := hl.e
        rcases H.dir he with h₁|h₁ <;> norm_num [covers,atM,he,h₁,PivotCase.first] at hh ⊢ <;>
          exact ⟨by linarith [(abs_le.mp hm).1],by linarith [(abs_le.mp hm).2]⟩
      simp [covers,atM,he,h]
      exact abs_le.mp hl.e
    by_cases he : c = .twoMinusS
    · norm_num [covers,atW,he]
      exact ⟨(abs_le.mp hl.y).1,(H.limits he).2.2⟩
    simp [covers,atW,he,h]
    exact abs_le.mp hl.y

