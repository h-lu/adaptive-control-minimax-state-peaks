module

public import PeakReview.PlanarProof.Sheet

/-! Linear consequences of the two exact product equations between
successive normalizations.  We certify each plane at the endpoints of
a rectangle, then use separate convexity of its square. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Tangents
open Mesh.Dual Mesh.Dual.Directions Mesh.Normal
open Quad

theorem segment {a b x : ℝ} (p q r s : ℝ) (h : a < b) (ha : a ≤ x) (hb : x ≤ b)
    (l : (p*a+q)^2 ≤ r*a+s) (u : (p*b+q)^2 ≤ r*b+s) :
    (p*x+q)^2 ≤ r*x+s := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  have ht := mul_nonneg (sq_nonneg p) (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left u (sub_nonneg.mpr ha),mul_nonneg (sub_nonneg.mpr h.le) ht]

theorem rectangle {x y hi : ℝ} (a b c : ℝ)
    (hx : 1/2 ≤ x ∧ x ≤ 3/4) (hy : 3/16 ≤ y ∧ y ≤ hi) (hz : 3/16 < hi)
    (ll : (b*(3/16)+(a*(1/2)+c))^2 ≤ 4194304*(1/2)*(3/16)+0)
    (lh : (b*hi+(a*(1/2)+c))^2 ≤ 4194304*(1/2)*hi+0)
    (hl : (b*(3/16)+(a*(3/4)+c))^2 ≤ 4194304*(3/4)*(3/16)+0)
    (hh : (b*hi+(a*(3/4)+c))^2 ≤ 4194304*(3/4)*hi+0) :
    (a*x+b*y+c)^2 ≤ 4194304*(x*y) := by
  have l := segment b (a*(1/2)+c) (4194304*(1/2)) 0 hz hy.1 hy.2 ll lh
  have u := segment b (a*(3/4)+c) (4194304*(3/4)) 0 hz hy.1 hy.2 hl hh
  have z := segment a (b*y+c) (4194304*y) 0 (by norm_num : (1:ℝ)/2<3/4) hx.1 hx.2
    (by linarith only [l]) (by linarith only [u])
  linarith only [z]

theorem scaled {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : c^2 ≤ 4194304 * (x*y)) (j : ℕ) :
    0 ≤ 1024 * ((j:ℝ)^2*x+y) - j*c := by
  have h := mul_le_mul_of_nonneg_left hc (sq_nonneg (j:ℝ))
  have ht : (j*c)^2 ≤ (1024*((j:ℝ)^2*x+y))^2 := by
    linarith only [h,sq_nonneg ((j:ℝ)^2*x-y)]
  have hn : 0 ≤ 1024*((j:ℝ)^2*x+y) := by positivity
  exact sub_nonneg.mpr (le_of_sq_le_sq ht hn)

def angles (u t w : Lin) : List Quad :=
  [1,2,3,4,6,8,12,16].map (fun j : ℕ => line (1024 • ((j*j) • u + t) - j • w))

def cuts (d : Bool) : List Quad :=
  bif d then
    angles Directions.V Directions.W (563 • q + 1114 • Directions.Z + 136 • o) ++
    angles Directions.V Directions.W (1128 • q + 1364 • Directions.Z - 335 • o) ++
    angles X Directions.Q (1963 • Directions.V + 300 • o)
  else
    angles Directions.V Directions.W (563 • q + 1010 • Directions.Z + 155 • o) ++
    angles Directions.V Directions.W (1301 • q + 1237 • Directions.Z - 441 • o) ++
    angles X Directions.Q (2595 • Directions.V + 280 • o)

variable {p : Mesh.Dual.Point} {c : Case}

theorem angles_ok {u t w : Lin} (hu : 0 ≤ u.val p) (ht : 0 ≤ t.val p)
    (hw : (w.val p)^2 ≤ 4194304 * (u.val p * t.val p)) :
    Satisfies p (angles u t w) := by
  intro r hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  simpa only [Quad.val,l_sub,l_smul,l_add,Nat.cast_mul,Nat.cast_ofNat,pow_two] using
    scaled hu ht hw j

theorem cuts_ok (hp : Proper p) (hb : extent p c) (hr : Satisfies p ratios) :
    Satisfies p (cuts c.later) := by
  simp only [ratios,okMore,okEq,q_sub,Quad.val,l_sub,Directions.W,v₁,w₁,Directions.Q,
    x₁,y₁,v,x,Directions.V,q,Directions.Z,X,Directions.t,Lin.val,Nat.reduceMod,sub_eq_zero] at hr
  obtain ⟨⟨⟨_,h₁⟩,h₂⟩,_⟩ := hr
  have hq : 1/2 ≤ p 6 ∧ p 6 ≤ 3/4 := by
    have hh := hb 6 (by decide)
    norm_num [lo,hi,scale] at hh
    constructor <;> linarith
  have hz := hb 18 (by decide)
  have hv := hb 19 (by decide)
  cases hd : c.later <;>
    norm_num [lo,hi,scale,hd] at hz hv <;>
    simp only [cuts,Bool.cond_true,Bool.cond_false,okMore] <;>
    refine ⟨⟨angles_ok (hp.nonneg _) (hp.nonneg _) ?_,
      angles_ok (hp.nonneg _) (hp.nonneg _) ?_⟩,angles_ok (hp.nonneg _) (hp.nonneg _) ?_⟩ <;>
    simp only [l_sub,l_smul,Directions.V,Directions.W,Directions.Q,X,q,Z,o,
      Lin.val,Nat.cast_ofNat,Nat.reduceMod,hp.one,mul_one,h₁,h₂]
  · exact rectangle 563 1010 155 hq (hi := 1) (by constructor <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [sub_eq_add_neg]
    exact rectangle 1301 1237 (-441) hq (hi := 1) (by constructor <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa only [add_zero] using segment 2595 280 4194304 0
      (by norm_num : (1:ℝ)/32 < 3/8) (x := p 19) (by linarith) (by linarith)
      (by norm_num) (by norm_num)
  · exact rectangle 563 1114 136 hq (hi := 769/1024) (by constructor <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [sub_eq_add_neg]
    exact rectangle 1128 1364 (-335) hq (hi := 769/1024) (by constructor <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa only [add_zero] using segment 1963 300 4194304 0
      (by norm_num : (1:ℝ)/32 < 3/4) (x := p 19) (by linarith) (by linarith)
      (by norm_num) (by norm_num)

end StatePeaks.Proof.PlanarProof.Tangents
