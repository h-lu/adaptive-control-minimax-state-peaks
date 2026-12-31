module

public import PeakReview.CorrectionProof.HighCheck
public import PeakReview.CorrectionProof.Lines

/-! From the exact fraction checks to nonpositive excess of the original trial. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.CorrectionProof

open FastBox Plane.Coeff Plane.Coeff.High

variable {p : Trial}

namespace Test

variable (B : Upper) (M N : Fr)

@[simp] theorem gap_val : (gap B).val = CorrectionProof.gap B.ref := by
  simp [gap, CorrectionProof.gap]

@[simp] theorem minimumM_val : (minimumM B).val = CorrectionProof.minimumM B.ref := by
  simp [minimumM, CorrectionProof.minimumM]

@[simp] theorem cap_val : (cap B).val = CorrectionProof.cap B.ref := by
  simp [cap, CorrectionProof.cap]

@[simp] theorem alpha_val : (alpha B M).val = CorrectionProof.alpha B.ref M.val := by
  simp [alpha, CorrectionProof.alpha]

@[simp] theorem baseLoss_val :
    (baseLoss B M N).val = CorrectionProof.baseLoss B.ref M.val N.val := by
  simp [baseLoss, CorrectionProof.baseLoss]

@[simp] theorem offset_val :
    (offset B M N).val = CorrectionProof.offset B.ref M.val N.val := by
  simp [offset, CorrectionProof.offset]

@[simp] theorem fitsLine_eq (A b d : Fr) :
    fitsLine B A b d = CorrectionProof.fitsLine B.ref A.val b.val d.val := by
  simp [fitsLine, CorrectionProof.fitsLine]

variable {B M N} {A : Fr} {i : ℕ}

theorem choose_sound (h : Region B.ref p M.val N.val)
    (hy : p.e * p.v ≤ 3/4 + p.f * p.s) (ha : p.a ≤ A.val)
    (hc : choose B M N A i = true) : p.htest := by
  rw [choose] at hc
  split at hc
  · rw [Upper.pass_val, Upper.L_val] at hc
    exact h.pass hy h.loss_bounds ha hc
  split at hc
  · rw [fitsLine_eq, Upper.rate_val, number0] at hc
    exact fitsLine_sound h.toLive hy ha (weakLine h) hc
  rw [fitsLine_eq, alpha_val, baseLoss_val] at hc
  exact fitsLine_sound h.toLive hy ha (jointLine h) hc

theorem sameSign_sound (h : Region B.ref p M.val N.val)
    (hy : p.e * p.v ≤ 3/4 + p.f * p.s)
    (hl : Line p (-(B.ref.rate M.val N.val) / 2)
      (CorrectionProof.offset B.ref M.val N.val))
    (hc : sameSign B M N i = true) : p.htest := by
  have ha := h.d.af.trans h.frange.2
  rw [sameSign] at hc
  split at hc
  · simp only [Upper.pass_val, Upper.F_val, Fr.max_val, Upper.L_val, Fr.div, Fr.mul,
      Fr.add, Fr.sub, Upper.rate_val, Upper.f_val, minimumM_val, Upper.s_val, Upper.H_val,
      number2] at hc
    refine h.pass hy ⟨?_, ?_⟩ ha hc
    · push_cast
      exact le_max_of_le_left h.loss_bounds.1
    push_cast
    refine max_le h.loss_bounds.2 ?_
    unfold Line CorrectionProof.offset at hl
    push_cast at hl
    obtain ⟨hr, _⟩ := h.rate_cap'
    linarith only [hl, mul_le_mul_of_nonneg_left h.t_bound hr]
  simp only [fitsLine_eq, Fr.div, Fr.mul, Fr.sub, Fr.add, Upper.F_val, Upper.rate_val,
    offset_val, alpha_val, baseLoss_val, number2, number3, number4] at hc
  refine fitsLine_sound h.toLive hy ha ?_ hc
  have hj := jointLine h
  unfold Line at *
  push_cast at hj hl ⊢
  linarith only [hj, hl]

theorem resolve_sound (h : Region B.ref p M.val N.val)
    (hy : p.e * p.v ≤ 3/4 + p.f * p.s)
    (he : 1 ≤ 2 * B.ref.e) (hs : 1 < B.ref.s) (hg : 0 < CorrectionProof.gap B.ref)
    (hc : resolve B M N i = true) : p.htest := by
  rw [resolve] at hc
  split at hc
  · exact choose_sound h hy (h.d.af.trans h.frange.2) hc
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hc
  rcases signs h he hs hg with ht | ht
  · exact sameSign_sound h hy ht hl
  exact choose_sound h hy (show p.a ≤ (cap B).val by rw [cap_val]; exact ht) hr

theorem improve_bound (h : Live B.ref p) (he : 1 ≤ 2 * B.ref.e) (hs : 1 < B.ref.s)
    (hm : p.m ≤ M.val) : p.m ≤ (improve B M).val := by
  obtain ⟨U, hu, hb⟩ := h.update he hs hm
  rw [Box.iterate] at hu
  dsimp only at hu
  simp only [improve, val_ite, Fr.lt, Upper.zeta_val, Fr.min_val, Fr.add,
    Fr.div, Fr.mul, number3, number4]
  split at hu
  · contradiction
  split at hu
  · contradiction
  split at hu
  next hx =>
    rw [ite_eq_left hx]
    injection hu with hi
    injection hi with _ hu
    rw [hu]
    exact hb
  next hx =>
    rw [ite_eq_right hx]
    exact hm

theorem extra_sound (h : Live B.ref p) (hc : extra B i = true) : p.excess ≤ 0 := by
  rw [extra, Bool.and_eq_true_iff, decide_eq_true_iff] at hc
  obtain ⟨hg, hr⟩ := hc
  simp only [Fr.le, Fr.lt, Fr.add, Fr.mul, Fr.div, number0, number1, number2, number3,
    number4, Upper.e_val, Upper.s_val, gap_val, Upper.Y_val, Upper.f_val] at hg
  obtain ⟨he, hs, hg, hy⟩ := hg
  let m := improve B (improve B B.M₀)
  let n := max (B.shrinkN m) (1/1000000)
  have hm : p.m ≤ m.val := by
    apply improve_bound h he hs
    apply improve_bound h he hs
    rw [Upper.M₀_val]
    exact h.m_bound
  have hv : Region B.ref p m.val n.val := by
    refine ⟨h, ?_, ?_, hm, ?_⟩
    · have hs' : 1 < (B.ref.s:ℝ) := by simpa using real_lt hs
      exact (h.d.motion (h.gap he).1 (hs'.trans_le h.srange.1)).2.1.trans_le hm
    · simp only [n, Fr.max_val, Fr.div, number1, number1000000, Rat.cast_max]
      exact lt_max_of_lt_right (by norm_num)
    simp only [n, Fr.max_val, Upper.shrinkN_val, Rat.cast_max]
    exact le_max_of_le_left (h.shrink hm)
  apply h.d.rising h.high
  · intro hsmall
    exact resolve_sound hv hsmall he hs hg hr
  intro hlarge
  have hh := real_lt hy
  push_cast at hh
  exfalso
  linarith only [hh, hlarge, h.fs, h.y_bound.2]

end Test

theorem highCheck_sound {c : Rect 4} {i : ℕ} (h : Live ⟨read c⟩ p)
    (hc : highCheck i c = true) : p.excess ≤ 0 := by
  rw [highCheck] at hc
  split at hc
  · rw [Direct.top_eq, hiTest, Upper.correct] at hc
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hc
    exact highLocal _ a h.sub ha p h.actual h.high h.inside
  exact Test.extra_sound (B := ⟨c⟩) h hc

end StatePeaks.Proof.CorrectionProof
