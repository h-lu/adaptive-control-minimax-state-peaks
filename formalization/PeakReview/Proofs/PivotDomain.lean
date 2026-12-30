module

public import PeakReview.Proofs.NameEdge

/-! The named endpoint lies in the exact half-space domain of its frozen polynomial. -/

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

theorem orient (r : ℝ) : ∃ s : ℤ, (s = -1 ∨ s = 1) ∧ s*|r| = r ∧ (s:ℝ)*r = |r| := by
  rcases le_total 0 r with h|h
  · exact ⟨1,.inr rfl,by simp [abs_of_nonneg h]⟩
  exact ⟨-1,.inl rfl,by simp [abs_of_nonpos h]⟩

theorem EdgeFailure.tests (H : EdgeFailure d c side p k)
    (hs : ep.sig*|d.r| = d.r) (ht : (ep.sig:ℝ)*d.r = |d.r|)
    (hw : whereAt ep.kind p k) (hl : label c side ep.kind ep.side) :
    test (0 ≤ ·) ep d.a d.b |d.r| := by
  have h := H.relation
  have hb := H.data.b.1
  have hh := mul_le_mul_of_nonneg_left H.box.1 hb.le
  have hh' := mul_le_mul_of_nonneg_left H.box.2.1 hb.le
  have strip (x : ℝ) (he : x = d.r*p) : 0 ≤ |d.r| - ep.sig*x ∧ 0 ≤ (ep.sig:ℝ)*x := by
    rw [he,←mul_assoc,ht]
    exact ⟨sub_nonneg.mpr (mul_le_of_le_one_right (abs_nonneg _) H.boundary.1.2),
      mul_nonneg (abs_nonneg _) H.boundary.1.1⟩
  rcases ep with ⟨s,l,t⟩
  cases l <;> dsimp only [whereAt,label,test] at *
  · rw [hw,mul_zero] at h
    linarith
  · rw [hw,mul_one] at h
    rw [hs]
    refine ⟨by linarith,by linarith,?_⟩
    intro hn
    split at hl
    · next he =>
      rw [hl,show d.r-d.a = d.b*k by linarith,mul_left_comm]
      exact mul_nonneg hb.le (H.box.2.2 he)
    exact (hn hl).elim
  · apply strip;rw [hw,mul_one] at h;exact h
  · apply strip;rw [hw,mul_neg_one] at h;exact h
  apply strip;rw [hw,mul_zero,add_zero] at h;exact h

structure Named (d : Pair) (c : PivotCase) (ep : EndCase) (p k : ℝ) : Prop where
  legal : d.Legal c.first
  domain : pivotDomain c ep (pt d.a d.b |d.r|)
  where_at : whereAt ep.kind p k
  line : d.a+d.b*k = d.r*p
  plus : ep.sig*|d.r| = d.r
  back : (ep.sig:ℝ)*d.r = |d.r|
  dir : c = .twoMinusS → ep.side = -1 ∨ ep.side = 1
  limits : c = .twoMinusS → d.b-d.a ≤ d.h ∧ (ep.side:ℝ)*d.m ≤ 0 ∧ d.w ≤ 0
  neg : score c ep.side d p k < 0

theorem EdgeFailure.named (H : EdgeFailure d c side p k) : ∃ ep, Named d c ep p k := by
  obtain ⟨s,hs,hs',hs''⟩ := orient d.r
  obtain ⟨l,v,hw,hl,he⟩ := H.name
  let ep : EndCase := ⟨s,l,v⟩
  have ht := H.tests (ep := ep) hs' hs'' hw hl
  refine ⟨ep,H.data.legal,⟨listed hs H.dir hl,rfl,H.data.distinct,
    inside H.data.a H.data.b H.data.u,?_⟩,hw,H.relation,hs',hs'',?_,?_,?_⟩
  · intro f hf
    rw [←Poly.at_form]
    apply (equivalent _ _ _ _).mpr _ f hf
    refine ⟨?_,ht⟩
    have ho := H.order
    change 0 ≤ if c.small then d.b-d.a else d.a-d.b
    split <;> split at ho <;> first | contradiction | exact sub_nonneg.mpr ho
  · intro h;change v = -1 ∨ v = 1;rw [he h];exact H.dir
  · intro h;unfold ep;dsimp;rw [he h];exact H.special h
  change score c v d p k < 0
  by_cases hc : c = .twoMinusS
  · rw [he hc];exact H.neg
  have hp : proj c v d.b = proj c side d.b := by cases c <;> first | rfl | contradiction
  rw [score,hp]
  exact H.neg

