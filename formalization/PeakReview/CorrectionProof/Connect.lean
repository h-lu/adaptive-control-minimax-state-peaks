module

public import PeakReview.CorrectionProof.Geometry
public import PeakReview.CorrectionProof.HighSound
public import PeakReview.Proofs.SmallRadius

/-!
The corrected policy in this theorem has D strictly above the cubic
threshold. Hence every negative-slope trial uses the extended enclosure.
The statement about all radii and the prescribed tree schedules elsewhere
in the development are unchanged.
-/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.CorrectionProof

open FastBox Plane Plane.Coeff Plane.Store Plane.Fire

theorem noHigh (hi : upperJob.ok) {p : Trial} (hp : p.ready) (hh : p.high) :
    p.excess ≤ 0 := by
  have hr : read top = highRoot := by
    funext i
    fin_cases i <;> decide +kernel
  have hx := highEntry p hp hh
  rw [← hr] at hx
  have hcov : Covered highCheck top := hi
  obtain ⟨c, hu, hm, tag, hc⟩ := hcov.contains _ hx
  rw [hr] at hu
  exact highCheck_sound (p := p) ⟨hu, hm, hp, hh⟩ hc

theorem remedyAbove (lo : extended.ok) {p : Trial} (hp : p.ready) (hh : ¬ p.high)
    (hD : threshold < p.D) (he : 0 < p.excess) : p.remedy := by
  have hcase : lowCase true p := ⟨hp, hh, iff_of_true rfl hD⟩
  have hr : read (bot true) = lowRoot true := by
    funext i
    fin_cases i <;> decide +kernel
  have hx := lowEntry true p hcase he
  rw [← hr] at hx
  have hcov : Covered (fun _ => Direct.bottom true) (bot true) := lo
  obtain ⟨c, hu, hm, _, hc⟩ := hcov.contains _ hx
  rw [hr] at hu
  change Direct.bottom true c = true at hc
  rw [Direct.bottom_eq, loTest, Lower.correct] at hc
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hc
  exact (Low.lowLocal true _ a hu ha p hcase hm he).2.2

theorem correctedControl (hi : upperJob.ok) (lo : extended.ok) {D : ℝ}
    (hl : threshold < D) : verified D false := by
  intro A w _ _ t i hp
  let p : Trial := ⟨makeTape D A w false false, t, i⟩
  have hp' : p.ready := ⟨hp.trace, hp.safe⟩
  rcases le_or_gt p.excess 0 with he | he
  · exact .inl he
  by_cases hh : p.high
  · exact .inl (noHigh hi hp' hh)
  obtain ⟨hd, ht, hy⟩ := remedyAbove lo hp' hh hl he
  exact .inr ⟨⟨hd, ht⟩, hy⟩

theorem finish (hi : upperJob.ok) (lo : extended.ok) : Claim.oneCorrection := by
  intro D hl hd K
  have hD := threshold_pos.trans hl
  have ho := optimal hD.le (upper_corrected hD hd (correctedControl hi lo hl))
  refine ⟨initial_action hD.le, ho.1, ho.2, ?_⟩
  intro A w ha hw
  refine ⟨differences_once ha hw, ?_⟩
  intro t i
  have hf := fits_path (corrected D) 0 ha hw t
  exact ⟨hf, corrected_eq (pop_of_fits hf) i⟩

end StatePeaks.Proof.CorrectionProof
