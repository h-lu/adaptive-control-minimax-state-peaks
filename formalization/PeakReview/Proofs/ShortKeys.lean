module

public import PeakReview.Proofs.PlusForm

/-! The two short parameter intervals cover every endpoint, with consistent signs at equality. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plus

open Scalar Scalar.Pair

variable {d : Pair} {l a b r w y z : ℝ} {k : PlusKey}

def coded (d : Pair) (short : Bool) (r w : ℝ) := ∃ br j x t, Choice d short br j x t r w

structure Ready (d : Pair) (short : Bool) : Prop where
  left : coded d short (-1) (base d short)
  middle : coded d short 0 (Plus.middle d short)
  right : coded d short d.a (d.b-d.a)
  split : coded d short (cut d short) (d.b-cut d short)

theorem short_ratio (H : d.Concern l) :
    ∃ br : Bool, ∃ x ∈ Set.Icc (0 : ℝ) 1,
      (if br then 1+x else x) = 2*d.A ∧
      (br = false → 2*d.a ≤ d.b) ∧ (br = true → d.b ≤ 2*d.a) := by
  have hA := H.hot.Ab
  rcases le_total (2*d.A) 1 with hh|hh
  · exact ⟨false,2*d.A,⟨by linarith [H.hot.Alo],hh⟩,rfl,fun _ => by
      linarith [mul_le_mul_of_nonneg_right hh H.b],by simp⟩
  exact ⟨true,2*d.A-1,⟨by linarith,by linarith [H.hot.Ahi]⟩,
    by simp,by simp,fun _ => by linarith [mul_le_mul_of_nonneg_right hh H.b]⟩

theorem short_keys (H : d.Concern l) : Ready d true := by
  obtain ⟨br,x,hx,he,hl,hu⟩ := short_ratio H
  have ht : (0:ℝ) < 2 := by norm_num
  have hn (j : Fin 4) : numbers true br j x d.b = (2*d.A,2) := by simp [numbers,he]
  have hb : d.b*(2*d.A) = 2*d.a := by linarith [H.hot.Ab]
  constructor
  · refine ⟨br,0,x,2,.inl rfl,hx,ht,hn _,?_,?_,?_⟩
    · change -(2:ℝ) = 2*(-1);ring
    · norm_num [magnitude]
    change 2*(d.b*2-d.b*(2*d.A)) = 2*(2*(d.b-d.a))
    rw [hb];ring
  · refine ⟨br,1,x,2,.inl rfl,hx,ht,hn _,?_,?_,?_⟩
    · change (0:ℝ) = 2*0;ring
    · norm_num [magnitude]
    cases br
    · have hh := hl rfl
      change d.b*2-2*0 = 2*min d.b (2*(d.b-d.a))
      rw [min_eq_left (by linarith)];ring
    have hh := hu rfl
    change 2*(d.b*2-d.b*(2*d.A)) = 2*min d.b (2*(d.b-d.a))
    rw [hb,min_eq_right (by linarith)];ring
  · refine ⟨br,2,x,2,.inl rfl,hx,ht,hn _,hb,?_,?_⟩
    · change 2*d.a = 2*|d.a|;rw [abs_of_nonneg H.a]
    change d.b*2-2*d.a = 2*(d.b-d.a)
    ring
  refine ⟨br,3,x,2,.inl rfl,hx,ht,hn _,?_,?_,?_⟩
  · change 2*(d.b*(2*d.A))-d.b*2 = 2*(2*d.a-d.b)
    rw [hb];ring
  · cases br
    · have hh : cut d true ≤ 0 := sub_nonpos.mpr (hl rfl)
      change -(2*cut d true) = _
      rw [abs_of_nonpos hh];ring
    have hh : 0 ≤ cut d true := sub_nonneg.mpr (hu rfl)
    change 2*cut d true = _
    rw [abs_of_nonneg hh]
  change 2*(d.b*2-d.b*(2*d.A)) = 2*(d.b-(2*d.a-d.b))
  rw [hb];ring

