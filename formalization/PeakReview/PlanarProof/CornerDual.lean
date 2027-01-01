module

public import PeakReview.PlanarProof.CornerPrice

/-!
Nonnegative weights for three support estimates and a projection constraint.
The coefficient of the unconstrained magnitude cancels when a = 1.
The remaining margin on that face is (1-b)^3 / b^2.
-/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Corner

structure Prices (a b s θ η φ : ℝ) : Prop where
  f : 0 ≤ φ
  t : φ ≤ θ
  l : θ ≤ 1
  y : 0 ≤ η
  g : b + a*(2*(1-a)*(1+η)-(θ+η)+2*a*φ) ≤ 0
  plus : 2*b + a*(2-3*a-a*φ-(θ+η)*s) ≤ 0
  minus : (θ+η)*s + 2 - 3*a - a*φ - 2*θ ≤ 0
  size : 9/5*(b^2-a*θ+a*η*(2*b-1)) ≤ a*(1+(2-θ+η)*s)
  cancel : (θ+b)*(1+b)+η*(1-b) = b*(1+θ+η)*s
  bound : (2+b-θ+η)*s ≤ 5-b

variable {a b s θ η φ : ℝ}

theorem enlarge {x y Y : ℝ} (hx : 0 ≤ x) (ha : floorA ≤ a)
    (h : x + floorA*Y ≤ 0) (hy : y ≤ Y) : x + a*y ≤ 0 := by
  have hp : 0 < floorA := by norm_num [floorA]
  have hY : Y ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [h,hx]) hp
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hy (hp.le.trans ha)) x).trans
    ((add_le_add_right (mul_le_mul_of_nonpos_right ha hY) x).trans h)

theorem lift_prices (p : Prices floorA b s θ η φ) (ha : floorA ≤ a)
    (hb : 0 ≤ b) : Prices a b s θ η φ := by
  have h := sub_nonneg.mpr ha
  have k := mul_nonneg h p.f
  refine ⟨p.f,p.t,p.l,p.y,enlarge hb ha p.g ?_,enlarge (by positivity) ha p.plus ?_,
    ?_,?_,p.cancel,p.bound⟩
  · linarith only [mul_nonneg h (show 0 ≤ 1+η-φ by linarith only [p.y,p.t,p.l])]
  · linarith only [k,h]
  · linarith only [p.minus,k,h]
  · have hx : 0 ≤ 9/5*b^2 := by positivity
    have hu : 9/5*b^2 + floorA*(9/5*(-θ+η*(2*b-1))-(1+(2-θ+η)*s)) ≤ 0 := by
      linarith only [p.size]
    linarith only [enlarge hx ha hu le_rfl]

theorem prices (ha : 24/25 ≤ a) (hb : 4/5 ≤ b) (hb' : b ≤ 1)
    (hs : 21/20 ≤ s) (hs' : s ≤ 7/5) :
    Prices a b s (wt b s / den b s) (wy b s / den b s) (wr s) := by
  have hp : 0 < b := by linarith
  have hq : 0 < s := by linarith
  have hd : 0 < den b s := by unfold den; positivity
  apply lift_prices _ ha hp.le
  constructor
  · unfold wr; linarith
  · exact (le_div_iff₀ hd).mpr (by linarith only [rect_theta hb hb' hs hs'])
  · exact (div_le_iff₀ hd).mpr (by linarith only [rect_remain hb hb' hs hs'])
  · exact div_nonneg (rect_price hb hb' hs hs') hd.le
  · field_simp
    linarith only [rect_g hb hb' hs hs']
  · field_simp
    linarith only [rect_plus hb hb' hs hs']
  · field_simp
    have h := nonneg_of_mul_nonneg_right (rect_minus hb hb' hs hs')
      (show 0 < floorA by norm_num [floorA])
    linarith only [h]
  · field_simp
    linarith only [rect_size hb hb' hs hs']
  · field_simp
    unfold wt wy den poly
    ring
  · field_simp
    unfold wt wy den poly
    linarith only [mul_nonneg hq.le (pow_nonneg (sub_nonneg.mpr hb') 3)]

end StatePeaks.Proof.PlanarProof.Corner
