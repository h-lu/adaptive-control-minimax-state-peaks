module

public import PeakReview.PlanarProof.CurveProof
public import PeakReview.CorrectionProof.Connect

/-! The full interval estimate also needs the low branch at and below the
cubic threshold. The extended test alone does not cover this case. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof

open FastBox Plane Plane.Coeff Plane.Store Plane.Fire CorrectionProof

theorem low_pass {ext : Bool} (hj : (curveJob ext).ok) {p : Trial}
    (hcase : lowCase ext p) (he : 0 < p.excess) : p.remedy := by
  have hr : read (bot ext) = lowRoot ext := by
    funext i
    cases ext <;> fin_cases i <;>
      norm_num [FastBox.read,bot,lowRoot,lowParams,Span.rat,Span.lo,Span.hi,Fr.val]
  have hx := lowEntry ext p hcase he
  rw [← hr] at hx
  have hcov : Covered (Curve.test ext) (bot ext) := hj
  obtain ⟨c, hu, hm, tag, hc⟩ := hcov.contains _ hx
  rw [hr] at hu
  unfold Curve.test at hc
  cases ht : Nat.beq tag 5
  · rw [ht,Bool.cond_false] at hc
    exact (Curve.sound (B := ⟨ext,c⟩) (p := p) ⟨hu,hm,hcase,he⟩ hc).elim
  rw [ht,Bool.cond_true,Direct.bottom_eq,loTest,Lower.correct] at hc
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hc
  exact (Low.lowLocal ext _ a hu ha p hcase hm he).2.2

theorem interval_of_jobs (hi : upperJob.ok) (lo : (curveJob true).ok)
    (sm : (curveJob false).ok) : Claim.interval := by
  intro p hp he
  by_cases hh : p.high
  · exact (he.not_ge (noHigh hi hp hh)).elim
  by_cases hD : threshold < p.D
  · exact low_pass lo ⟨hp, hh, iff_of_true rfl hD⟩ he
  exact low_pass sm ⟨hp, hh, iff_of_false (by decide) hD⟩ he

theorem verified_of_interval (h : Claim.interval) (D : ℝ) (b : Bool) : verified D b := by
  intro A w _ _ t i hp
  let p : Trial := ⟨makeTape D A w b false,t,i⟩
  rcases le_or_gt p.excess 0 with he | he
  · exact .inl he
  obtain ⟨hd,hh,hy⟩ := h p ⟨hp.trace,hp.safe⟩ he
  exact .inr ⟨⟨hd,hh⟩,hy⟩

theorem small_of_interval (h : Claim.interval) {D : ℝ} (hD : 0 ≤ D) (hd : D ≤ 4/3) :
    retained D (smallStep D) ∧ peak D (online D (smallStep D)) = ENNReal.ofReal (P D) := by
  refine ⟨fun _ _ ha hw => (small_short _).retains ha hw,?_⟩
  rcases hD.eq_or_lt with rfl | hD
  · exact zero_small
  exact (optimal hD.le (upper_small hD hd (verified_of_interval h _ _))).2

theorem plain_of_interval (h : Claim.interval) {D : ℝ} (hD : 0 ≤ D) (hd : D ≤ threshold) :
    peak D (coefficient 2 D) = ENNReal.ofReal (P D) := by
  rcases hD.eq_or_lt with rfl | hD
  · exact zero_plain
  exact (optimal hD.le (upper_plain hD hd (verified_of_interval h _ _))).2

end StatePeaks.Proof.PlanarProof
