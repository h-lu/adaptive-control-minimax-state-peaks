module

public import PeakReview.Proofs.LowSign

/-! The correction tests on the whole real coefficient interval, including its endpoints. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

namespace Low

variable {B : Box}

def trialBound (p : Trial) := 1/5+(1+p.L-p.s)*p.v/(2*p.nMag)

theorem Live.test_bound (h : Live B p) (hc : Correction B) :
    0 ≤ trialBound p ∧ trialBound p ≤ B.bound := by
  have hn := hc.positive.2.1
  have hp : 0 < 2*p.nMag := by linarith [h.nrange.1]
  have hs : p.s ≤ 1+p.L := by
    linarith only [h.d.before.1,mul_nonneg h.d.f01.1 (m0 p)]
  have ht := sub_le_sub (add_le_add (le_refl 1) h.budgets.1) h.s_lower
  have hx := sub_nonneg.mpr hs
  have hv := h.fall.vpos
  have he := mul_le_mul ht h.t_bound hv.le (hx.trans ht)
  rw [trialBound,Box.bound];push_cast
  exact ⟨add_nonneg (by norm_num) (div_nonneg (mul_nonneg hx hv.le) hp.le),
    add_le_add le_rfl (div_le_div₀ ((mul_nonneg hx hv.le).trans he) he
      (by positivity) (mul_le_mul_of_nonneg_left h.nrange.1 (by norm_num)))⟩

theorem Live.last_test (h : Live B p) (hc : Correction B) (c : ℝ) (h₀ : c ∈ Set.Icc 0 1) :
    c*(203/250+trialBound p+53/100*p.s-c*p.m*p.v/p.nMag) ≤ 7/2 := by
  obtain ⟨hm,hn,_,ht⟩ := hc.positive
  have hN := (hn.trans_le h.nrange.1).trans_le h.nrange.2
  have hh := h.test_bound hc
  have hS := (s0 p).trans h.s_bound
  have hX : 0 ≤ 203/250+B.bound+53/100*B.S := by
    apply Rat.cast_nonneg (K := ℝ) |>.mp
    push_cast
    linarith [hh.1,hh.2]
  have hY : 0 ≤ B.m*B.t/B.N :=
    div_nonneg (mul_nonneg (Rat.cast_pos.mp hm).le (Rat.cast_pos.mp ht).le) (Rat.cast_pos.mp hN).le
  have ha := Boxes.quadratic_le hX hY (show (0:ℚ) ≤ 1 by norm_num) h₀.1 (by simpa using h₀.2)
  have hu : (quadraticQ (203/250+B.bound+53/100*B.S) (B.m*B.t/B.N) 1:ℝ) ≤ 7/2 :=
    by simpa [Box.last] using real_le hc.test₂
  apply le_trans _ (ha.trans hu)
  push_cast
  apply mul_le_mul_of_nonneg_left _ h₀.1
  have hy := div_le_div₀ (mul_nonneg (m0 p) h.fall.vpos.le)
    (mul_le_mul h.mrange.1 h.t_lower ht.le (m0 p)) (hn.trans_le h.nrange.1) h.nrange.2
  rw [mul_assoc c p.m, mul_div_assoc c]
  linarith only [h.s_bound,hh.2,mul_le_mul_of_nonneg_right hy h₀.1]

theorem Live.remedy (h : Live B p) (hc : Correction B) : p.remedy := by
  have he := real_le hc.near
  push_cast at he
  refine ⟨h.actual.2.2.mp hc.en,⟨h.orient hc,?_⟩,h.sufficient ((h.crossing hc.np).trans he)⟩
  have ht : trialBound p ≤ 2233/500 :=
    (h.test_bound hc).2.trans (by simpa using real_le hc.test₁)
  unfold trialBound Trial.L at ht
  rw [←add_assoc 1] at ht
  refine ⟨ht,?_⟩
  intro c h₀
  have hh := h.last_test hc c h₀
  unfold trialBound Trial.L at hh
  rw [←add_assoc 1] at hh
  exact hh

theorem lowLocal : Claim.lowLocal := by
  intro ext c reason hu he p hp hin hb
  let B : Box := ⟨ext,c⟩
  have h : Live B p := ⟨hu,hin,hp,hb⟩
  obtain ⟨hr,hc⟩ := h.only_correction (B.agree.symm.trans he)
  exact ⟨hr,hc.en,h.remedy hc⟩

