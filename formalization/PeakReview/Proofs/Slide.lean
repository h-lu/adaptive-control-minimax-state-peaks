module

public import PeakReview.Proofs.PivotSelection

/-! Move a point of an affine line to the boundary of a closed rectangle, allowing zero step. -/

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

theorem edge_time {x v l h : ℝ} (hx : x ∈ Set.Icc l h) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (x+t*v = l ∨ x+t*v = h) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) t, x+s*v ∈ Set.Icc l h := by
  rcases hv.lt_or_gt with hv|hv
  · refine ⟨(l-x)/v,div_nonneg_of_nonpos (sub_nonpos.mpr hx.1) hv.le,
      .inl (by rw [div_mul_cancel₀ _ hv.ne,add_sub_cancel]),?_⟩
    rintro s ⟨hs,ht⟩
    exact ⟨by linarith [(le_div_iff_of_neg hv).mp ht],
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs hv.le)).trans hx.2⟩
  refine ⟨(h-x)/v,div_nonneg (sub_nonneg.mpr hx.2) hv.le,
    .inr (by rw [div_mul_cancel₀ _ hv.ne',add_sub_cancel]),?_⟩
  rintro s ⟨hs,ht⟩
  exact ⟨hx.1.trans (le_add_of_nonneg_right (mul_nonneg hs hv.le)),
    by linarith [(le_div_iff₀ hv).mp ht]⟩

def edge (l h p k : ℝ) :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧ k ∈ Set.Icc l h ∧ (p = 0 ∨ p = 1 ∨ k = l ∨ k = h)

theorem hit {l h : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hk : k ∈ Set.Icc l h)
    (hb : b ≠ 0) (hr : r ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ edge l h (p+t*b) (k+t*r) := by
  obtain ⟨t,ht,he,hs⟩ := edge_time hp hb
  obtain ⟨u,hu,hf,hv⟩ := edge_time hk hr
  rcases le_total t u with h|h
  · exact ⟨t,ht,hs _ ⟨ht,le_rfl⟩,hv _ ⟨ht,h⟩,he.imp_right Or.inl⟩
  exact ⟨u,hu,hs _ ⟨hu,h⟩,hv _ ⟨hu,le_rfl⟩,.inr (.inr hf)⟩

theorem score_affine (d : Pair) (c : PivotCase) (side : ℤ) (p k t : ℝ) :
    score c side d (p+t*d.b) (k+t*d.r) = score c side d p k +
      t*(score c side d d.b d.r-score c side d 0 0) := by
  unfold score scalar
  ring

structure EdgeFailure (d : Pair) (c : PivotCase) (side : ℤ) (p k : ℝ) : Prop
    extends Row d c side where
  relation : d.a+d.b*k = d.r*p
  boundary : edge (lower c side) (upper c side) p k
  neg : score c side d p k < 0

theorem Failed.slide (H : Failed d c side) :
    ∃ p k, EdgeFailure d c side p k := by
  have hz := H.data.Z
  have hz' := zero_lt_one.trans_le hz
  have hp : 1/d.Z ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,(div_le_one hz').mpr hz⟩
  have hk : d.t/d.Z ∈ Set.Icc (lower c side) (upper c side) := ⟨H.lo,H.hi⟩
  have he (v : ℝ) : d.a+d.b*(d.t/d.Z+v*d.r) = d.r*(1/d.Z+v*d.b) := by
    rw [Pair.r];field_simp;ring
  have hr := abs_pos.mp H.data.u.1
  have hb := H.data.b.1.ne'
  rcases le_total (score c side d d.b d.r) (score c side d 0 0) with h|h
  · obtain ⟨v,hv,hw⟩ := hit hp hk hb hr
    refine ⟨_,_,H.toRow,he v,hw,?_⟩
    rw [score_affine]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hv
      (sub_nonpos.mpr h))).trans_lt H.bad
  obtain ⟨v,hv,hw⟩ := hit hp hk (neg_ne_zero.mpr hb) (neg_ne_zero.mpr hr)
  rw [mul_neg,mul_neg,←neg_mul,←neg_mul] at hw
  refine ⟨_,_,H.toRow,he (-v),hw,?_⟩
  rw [score_affine]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv)
    (sub_nonneg.mpr h))).trans_lt H.bad

