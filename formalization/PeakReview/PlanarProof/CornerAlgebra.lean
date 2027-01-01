module

public import PeakReview.PlanarProof.CornerDual

/-! Combine the three first-row bounds and the second-row bound, keeping
the signed projection error until its two coefficients can be compared. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Corner

variable {a b s θ η φ v w g r d F G : ℝ}

theorem Prices.signed (p : Prices a b s θ η φ) (ha : 0 ≤ a)
    (he : |a*v-b*w| ≤ r) :
    (a*θ+b-a*(θ+η)*s)*(a*v-b*w) + (a*(2-3*a-θ-a*φ)+b)*r ≤ 0 := by
  have hr := (abs_nonneg _).trans he
  by_cases ht : 0 ≤ a*θ+b-a*(θ+η)*s
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp he).2 ht,
      mul_nonpos_of_nonpos_of_nonneg p.plus hr]
  · linarith only [mul_le_mul_of_nonpos_left (abs_le.mp he).1 (le_of_not_ge ht),
      mul_nonpos_of_nonpos_of_nonneg p.minus (mul_nonneg ha hr)]

theorem Prices.cost (p : Prices a b s θ η φ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 9/5) (hs : 0 ≤ s) :
    ((a*θ+b)*(a+b)+a*η*(a+b-2*a*b))*w +
      a*(a*(2-θ+η)+b)*s - a*b*(1+θ+η)*w*s ≤ a*(6-a-b) := by
  have h : w*(b^2-a*θ+a*η*(2*b-1)) ≤ a*(1+(2-θ+η)*s) := by
    rcases le_total 0 (b^2-a*θ+a*η*(2*b-1)) with hc|hc
    · exact (mul_le_mul_of_nonneg_right hw' hc).trans p.size
    · refine (mul_nonpos_of_nonneg_of_nonpos hw hc).trans (mul_nonneg ha ?_)
      exact add_nonneg zero_le_one (mul_nonneg (by linarith only [p.l,p.y]) hs)
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha'),
    mul_le_mul_of_nonneg_left p.bound ha,congrArg (fun x : ℝ => a*w*x) p.cancel]

theorem Prices.combine (p : Prices a b s θ η φ) (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hw' : w ≤ 9/5) (hs : 0 ≤ s)
    (hg : 0 ≤ g) (he : |a*v-b*w| ≤ r) (hd : a*d ≤ r+s*g)
    (hv : (a*v-a+(2*a-1)*g)*s ≤ (a+b-2*a*b)*w)
    (hR : 2*F ≤ v+w+(1-v)*s+d-2*r)
    (hH : 2*F ≤ v+w+(1-v-g)*s+(1-a)*d)
    (hU : 2*F ≤ (2-g)*s+(2-a)*d)
    (hS : 2*G ≤ v+w+(1-w)*s+d) :
    2*(a*(F-r)+b*G) ≤ 6-a-b := by
  have hF : 2*F ≤ θ*(v+w)+(2-θ-θ*v-(1-φ)*g)*s+(2-a-θ+a*φ)*d-2*φ*r := by
    linarith only [mul_le_mul_of_nonneg_left hR p.f,
      mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr p.t),
      mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr p.l)]
  have hK : 0 ≤ a*(2-a-θ+a*φ)+b :=
    add_nonneg (mul_nonneg ha.le (by linarith only [ha',p.l,mul_nonneg ha.le p.f])) hb
  have hD := mul_le_mul_of_nonneg_left hd hK
  have hV := mul_le_mul_of_nonneg_left hv (mul_nonneg ha.le p.y)
  have hE := p.signed ha.le he
  have hL := p.cost ha.le ha' hw hw' hs
  apply le_of_mul_le_mul_left _ ha
  linarith only [hL,hE,hV,hD,mul_nonpos_of_nonpos_of_nonneg p.g (mul_nonneg hg hs),
    mul_le_mul_of_nonneg_left hF (mul_nonneg ha.le ha.le),
    mul_le_mul_of_nonneg_left hS (mul_nonneg ha.le hb)]

end StatePeaks.Proof.PlanarProof.Corner
