module

public import PeakReview.PlanarProof.CornerAlgebra
public import PeakReview.PlanarProof.CornerSupport

/-! An analytic region for the mixed inequality. All magnitudes refer to
the actual point. The derivation does not require choosing a sign of a row. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Corner
open Plane Mesh

variable {L z : Point} {s d a b g : ℝ}

theorem proj_le (ha : 0 ≤ a) (hb : 0 ≤ b) (L : Point) :
    abs (a * |L 0| - b * |L 1|) ≤ |planePair a b ⬝ᵥ L| := by
  rw [Cuts.project_pair]
  have h := abs_sub_abs_le_abs_sub (a*L 0) (b*L 1)
  have h' := abs_sub_abs_le_abs_sub (b*L 1) (a*L 0)
  rw [abs_sub_comm (b*L 1)] at h'
  rw [abs_mul a,abs_mul b,abs_of_nonneg ha,abs_of_nonneg hb] at h h'
  exact abs_le.mpr ⟨by linarith only [h'],h⟩

theorem Ratio.cap (h : Ratio L z s d) (ha : 0 ≤ a) (b : ℝ) :
    a*d ≤ |planePair a b ⬝ᵥ L| + s * |planePair a b ⬝ᵥ z| := by
  have he : a*cross L z = (planePair a b ⬝ᵥ L)*z 1-L 1*(planePair a b ⬝ᵥ z) := by
    rw [Cuts.project_pair,Cuts.project_pair,cross];ring
  have hc := abs_sub_le ((planePair a b ⬝ᵥ L)*z 1) 0 (L 1*(planePair a b ⬝ᵥ z))
  rw [← he,sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg ha,abs_mul,abs_mul] at hc
  apply le_of_mul_le_mul_right _ h.pos
  rw [mul_assoc,h.det,add_mul,mul_right_comm s,h.slope]
  exact hc

theorem first_cap (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (hr : Ratio L z s d) (hs : 0 ≤ s)
    (hv : |L 0| ≤ 1+(1-a) * |z 0|+(1-b) * |z 1|-|planePair a b ⬝ᵥ z|) :
    (a * |L 0|-a+(2*a-1) * |planePair a b ⬝ᵥ z|)*s ≤ (a+b-2*a*b) * |L 1| := by
  have hu := (abs_le.mp (proj_le ha.1 hb z)).2
  have he : a * |L 0|-a+(2*a-1) * |planePair a b ⬝ᵥ z| ≤ (a+b-2*a*b) * |z 1| := by
    linarith only [mul_le_mul_of_nonneg_left hv ha.1,
      mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha.2)]
  rw [← hr.slope,← mul_assoc,mul_right_comm (a+b-2*a*b)]
  exact mul_le_mul_of_nonneg_right he hs

structure Region (p : Mix) : Prop where
  a : 24/25 ≤ p.a
  b : 4/5 ≤ p.b
  v : 1 ≤ |p.v 0|
  w : 11/10 ≤ |p.v 1|
  top : |p.v 1| ≤ 9/5
  lower : 21 * |p.z 1| ≤ 20 * |p.v 1|
  upper : 5 * |p.v 1| ≤ 7 * |p.z 1|
  room : (1-p.a) * |p.z 0|+(1-p.b) * |p.z 1| ≤ |p.v 0|-13/20

theorem region_ok {p : Mix} {j : ℕ} (hp : mixDomain j p) (hc : Region p) : mixGoal p := by
  obtain ⟨ha,hb,hq,hg,hr,_,_,hv,hw,hR,hH,hU,hS,_⟩ := hp
  let s := |p.v 1| / |p.z 1|
  let d := |cross p.v p.z| / |p.z 1|
  have ht : 0 < |p.z 1| := by linarith only [hc.upper,hc.w]
  have h : Ratio p.v p.z s d := ⟨ht,div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ ht.ne'⟩
  have hs : 21/20 ≤ s := (le_div_iff₀ ht).mpr (by linarith only [hc.lower])
  have hs' : s ≤ 7/5 := (div_le_iff₀ ht).mpr (by linarith only [hc.upper])
  have hs₀ : 0 ≤ s := by linarith only [hs]
  have hp := prices hc.a hc.b hb.2 hs hs'
  have hd := h.cap ha.1 p.b
  have hg' : |planePair p.a p.b ⬝ᵥ p.z| ≤ 7/20 := by linarith only [hc.room,hv]
  have hu : |planePair p.a p.b ⬝ᵥ p.z| * s+p.a*d ≤ p.a * |p.v 0|+p.b * |p.v 1| := by
    have h₁ := mul_le_mul hc.a hc.v (by norm_num) ha.1
    have h₂ := mul_le_mul hc.b hc.w (by norm_num) hb.1
    have h₃ := mul_le_mul hg' hs' hs₀ (by norm_num)
    linarith only [hd,h₁,h₂,h₃,hr,hq.2]
  have hh : (sliced p.z |p.v 0| (1-p.a) (1-p.b) (1-|planePair p.a p.b ⬝ᵥ p.z|)).Nonempty := by
    apply exists_row (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hg) (abs_nonneg _)
    linarith only [hv]
  have h₁ := full_of ha.1 hb.1 (abs_nonneg _) hh
  have h₂ : (sliced p.z |p.v 1| 1 1 1).Nonempty := by
    apply exists_row zero_le_one zero_le_one zero_le_one (abs_nonneg _)
    simpa only [oneNorm,one_mul,add_assoc] using hw
  have h₃ : (sliced p.z 0 (1-p.a/2) (1-p.b/2) (1-|planePair p.a p.b ⬝ᵥ p.z|/2)).Nonempty := by
    refine ⟨0,?_⟩
    simp only [sliced,Set.mem_ofPred_eq,Pi.zero_apply,zero_dotProduct,sub_zero,abs_zero]
    exact ⟨by linarith only [ha.2],by linarith only [hb.2],by linarith only [hg]⟩
  have ht' := hp.combine (v := |p.v 0|) (w := |p.v 1|) (F := p.F) (G := p.G)
    (by linarith only [hc.a]) ha.2 hb.1 (abs_nonneg _) hc.top hs₀
    (abs_nonneg _) (proj_le ha.1 hb.1 p.v) hd (first_cap ha hb.1 h hs₀ hv)
    (by linarith only [hR,h.radius h₁])
    (by linarith only [hH,h.half hh h₁ hu])
    (by linarith only [hU,h.central h₃])
    (by linarith only [hS,h.radius h₂])
  unfold mixGoal
  linarith only [ht',mul_le_mul_of_nonneg_left hq.1
    (show 0 ≤ 2-p.a-p.b by linarith only [ha.2,hb.2])]

end StatePeaks.Proof.PlanarProof.Corner
