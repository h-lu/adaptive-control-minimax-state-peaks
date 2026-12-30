module

public import PeakReview.Proofs.ShortKeys

/-! The long-range pair of parameterizations is needed only at the final test. -/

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

theorem long_ratio (H : d.Concern l) :
    ∃ br : Bool, ∃ x ∈ Set.Icc (0 : ℝ) 1,
      (if br then 1+d.b*x else x) = (1+d.b)*d.A ∧
      (br = false → cut d false ≤ 0) ∧ (br = true → 0 ≤ cut d false) := by
  have he : cut d false = (1+d.b)*d.A-1 := by simp [cut,mul_comm]
  rcases le_total (cut d false) 0 with h|h
  · exact ⟨false,(1+d.b)*d.A,⟨mul_nonneg (by linarith [H.b]) H.hot.Alo,
      by linarith⟩,rfl,fun _ => h,by simp⟩
  have hi : cut d false ≤ d.b := by
    linarith [mul_le_of_le_one_right (show 0 ≤ 1+d.b by linarith [H.b]) H.hot.Ahi.le]
  refine ⟨true,cut d false/d.b,⟨div_nonneg h H.b,(div_le_one H.hot.bp).mpr hi⟩,
    ?_,by simp,fun _ => h⟩
  rw [ite_eq_left rfl,mul_div_cancel₀ _ H.hot.bp.ne'];linarith

theorem long_keys (H : d.Concern l) : Ready d false := by
  have hx := And.intro H.hot.Alo H.hot.Ahi.le
  have hn (j : Fin 4) (h : j ≠ 3) : numbers false false j d.A d.b = (1*d.A,1) := by
    simp [numbers,h]
  have hb : d.b*(1*d.A) = d.a := by rw [one_mul,mul_comm,H.hot.Ab]
  constructor
  · refine ⟨false,0,d.A,1,.inr (.inl rfl),hx,zero_lt_one,hn _ (by decide),?_,?_,?_⟩
    · change -(1:ℝ) = 1*(-1);ring
    · norm_num [magnitude]
    change (0:ℝ) = 1*0
    ring
  · refine ⟨false,1,d.A,1,.inr (.inl rfl),hx,zero_lt_one,hn _ (by decide),?_,?_,?_⟩
    · change (0:ℝ) = 1*0;ring
    · norm_num [magnitude]
    change d.b*1-1*0 = 1*d.b
    ring
  · refine ⟨false,2,d.A,1,.inr (.inl rfl),hx,zero_lt_one,hn _ (by decide),?_,?_,?_⟩
    · change d.b*(1*d.A) = 1*d.a;rw [hb,one_mul]
    · change 1*d.a = 1*|d.a|;rw [abs_of_nonneg H.a]
    change d.b*1-1*d.a = 1*(d.b-d.a)
    ring
  obtain ⟨br,x,hx,he,hl,hu⟩ := long_ratio H
  refine ⟨br,3,x,1+d.b,.inr (.inr rfl),hx,by linarith [H.b],?_,?_,?_,?_⟩
  · simp [numbers,he]
  · change (1+d.b)*d.A*(1+d.b)-(1+d.b) = (1+d.b)*(d.A*(1+d.b)-1)
    ring
  · cases br
    · change -((1+d.b)*cut d false) = _
      rw [abs_of_nonpos (hl rfl)];ring
    change (1+d.b)*cut d false = _
    rw [abs_of_nonneg (hu rfl)]
  change d.b*(1+d.b)-(1+d.b)*cut d false = _
  ring

theorem cut_range (H : d.Concern l) (short : Bool) : -1 ≤ cut d short ∧ cut d short ≤ 1 := by
  cases short
  · have hp : 0 ≤ 1+d.b := by linarith [H.b]
    change -1 ≤ d.A*(1+d.b)-1 ∧ d.A*(1+d.b)-1 ≤ 1
    constructor <;> linarith [mul_nonneg H.hot.Alo hp,
      mul_le_of_le_one_left hp H.hot.Ahi.le,H.toGood.b₁]
  change -1 ≤ 2*d.a-d.b ∧ 2*d.a-d.b ≤ 1
  constructor <;> linarith [H.a,H.hot.lt,H.toGood.b₁]

