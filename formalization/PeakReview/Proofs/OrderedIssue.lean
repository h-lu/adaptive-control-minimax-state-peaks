module

public import PeakReview.Proofs.GainIssue

/-! A strict violation yields an ordered gain issue at the very same regressor magnitude. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

namespace Pair

variable {d : Pair} {first : Bool}

theorem ordered_issue (h : B.exitData D)
    (hc : 1 ≤ ‖B.z‖ → B.aim (clip (B.x (dominant B.z)/B.z (dominant B.z))))
    (h₀ : |B.z B.i| ≤ 1 → B.aim 0) (hf : ¬B.aim (gain B.z B.x)) :
    (ordered B B.i).Issue (gain B.z B.x) := by
  obtain ⟨hb,hD,hz,_,hw,hs⟩ := h
  have hm : 1 < ‖B.z‖ := by
    by_contra! hn
    have hg : gain B.z B.x = 0 := by simp [gain,not_lt.mpr hn]
    rw [hg] at hf
    exact hf (h₀ ((abs_coord _ _).trans hn))
  have hd : balance B.z < 1 := by
    by_contra! hn
    apply hf
    simp only [gain,ite_eq_left (And.intro hm hn)]
    exact hc hm.le
  have ha := fails_zero (hc hm.le) hf
  rw [Probe.aim,zero_mul,sub_zero] at ha
  refine ⟨ordered_good hb,by rwa [ordered_M],by rwa [ordered_balance],?_,?_,?_,?_,
    gain_le ..,?_,?_,?_⟩
  · rw [ordered_s];exact hs.trans (one_div_le_one_div_of_le zero_lt_two hD)
  · rw [ordered_s,ordered_M]
    exact hs.trans (one_div_le_one_div_of_le (zero_lt_one.trans hm) hz)
  · rw [ordered_s,ordered_g];exact lt_of_not_ge ha
  · rw [ordered_s,ordered_g];exact lt_of_not_ge hf
  · rw [ordered_M,ordered_X,ordered_Y]
    intro hm'
    have hv : oneNorm B.z - 1 < ‖B.x‖ := lt_of_not_ge fun h => hw (.inr ⟨hm',hd,h⟩)
    rw [Plane.Gain.sum_abs B.z B.i] at hv
    have he : max |B.x B.i| |B.x (other B.i)| = ‖B.x‖ := by
      rcases le_total |B.x B.i| |B.x (other B.i)| with ht|ht
      · rw [max_eq_right ht,Plane.max_coord B.x (other B.i) (by rwa [Plane.twice])]
      rw [max_eq_left ht,Plane.max_coord B.x B.i ht]
    rw [he]
    exact ⟨hv,by simp [gain,hd.not_ge,hm'.not_ge]⟩
  · rw [ordered_M];exact fun hh => ordered_same B B.i hm hh hd
  rw [ordered_M]
  intro hh h' ht
  exact ordered_law B B.i hm hh hd h' (dominant_of_lt ht)

theorem rev_damp (d : Pair) : d.rev.damped = d.damped := by
  rw [damped,damped,rev_X,rev_Y]
  simp [rev,neg_div_neg_eq]

theorem flip_damp (d : Pair) : d.flip.damped = -d.damped := by
  rw [damped,damped,flip_X,flip_Y]
  simp [flip,neg_div,neg_mul,clip_neg]

theorem Issue.rev (H : d.Issue l) : d.rev.Issue l := by
  have hm : d.rev.M = d.M := by simp [M,Pair.rev]
  have ha : d.rev.agree ↔ d.agree := by rw [agree,agree,rev_X,rev_Y];simp [Pair.rev]
  refine ⟨H.toGood.rev,hm.symm ▸ H.large,by simpa [Pair.rev] using H.close,
    by simpa using H.shalf,by rw [hm];simpa using H.sm,?_,?_,H.lam,?_,?_,?_⟩
  · rw [rev_s,rev_g,abs_neg,abs_neg];exact H.zero
  · rw [rev_s,rev_g,mul_neg,←neg_sub',abs_neg,abs_neg];exact H.fail
  · rw [hm,rev_X,rev_Y]
    simpa [Pair.rev] using H.high
  · rw [hm,ha,rev_X]
    simpa [Pair.rev] using H.same
  rw [hm,ha,rev_damp]
  simpa [Pair.rev] using H.law

theorem Issue.flip (H : d.Issue l) : d.flip.Issue (-l) := by
  have ha : d.flip.agree ↔ d.agree := by
    rw [agree,agree,flip_X,flip_Y,neg_div,neg_div,neg_mul_neg];rfl
  refine ⟨H.toGood.flip,H.large,H.close,by simpa using H.shalf,
    by rw [flip_s,abs_neg];exact H.sm,?_,?_,by rw [abs_neg];exact H.lam,?_,?_,?_⟩
  · rw [flip_s,flip_g,abs_neg];exact H.zero
  · rw [flip_s,flip_g,neg_mul_neg,abs_neg];exact H.fail
  · rw [flip_X,flip_Y,abs_neg,abs_neg,neg_eq_zero];exact H.high
  · rw [ha,flip_X,neg_div,neg_mul_neg];exact H.same
  rw [ha,flip_damp,neg_inj];exact H.law

