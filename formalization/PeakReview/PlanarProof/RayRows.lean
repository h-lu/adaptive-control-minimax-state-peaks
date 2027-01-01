module

public import PeakReview.PlanarProof.RealWidths

/-! Polynomial inequalities for two coefficients in the unit interval
and for an absolute determinant. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.RayRows
open Mesh Mesh.Dual Mesh.Dual.Directions Mesh.Normal Quad
local infixl:71 " ⋄ " => Quad.prod

def proj (pos : Bool) (i j : Lin) : List Quad :=
  let u := bif pos then b ⋄ (o-i) else line (0 • o) - b ⋄ (o-i)
  [line j-a ⋄ i+u,line j+a ⋄ i-u,line (j-a+2 • (o-i)),line (j-b+2 • i)] ++
    (bif pos then [] else [line (j-a+(o-i)),line (j-b+i),line (j+o-a-b)])

def area (same : Bool) (i j d : Lin) : List Quad :=
  [line d,line (i+j-d),line (2 • o-i-j-d)] ++
    (bif same then [] else equation (line (d-i-j)+2 • (i ⋄ j)))

variable {e : Dual.Point} {i j d : Lin}

theorem proj_ok (ho : o.val e = 1) (ha : 0 ≤ a.val e) (ha' : a.val e ≤ 1)
    (hb : 0 ≤ b.val e) (hb' : b.val e ≤ 1)
    (hp : 0 ≤ i.val e) (hp' : i.val e ≤ 1) {s : Bool}
    (hj : j.val e = |a.val e*i.val e - (bif s then b.val e*(1-i.val e)
      else -(b.val e*(1-i.val e)))|) : Satisfies e (proj s i j) := by
  cases s <;> simp [proj,okCons,okNil,q_sub,Quad.val,l_sub,l_add,l_smul,ho] at hj ⊢
  all_goals
    have hh := abs_le.mp hj.ge
    repeat' apply And.intro
    all_goals nlinarith

theorem gap_bounds {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (s : Bool) :
    0 ≤ gap s x y ∧ gap s x y ≤ x+y ∧ gap s x y ≤ 2-x-y ∧ gap s x y ≤ 1 := by
  cases s
  · simp only [gap,Bool.cond_false]
    have h := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')
    have l := mul_nonneg hx (sub_nonneg.mpr hy')
    have r := mul_nonneg hy (sub_nonneg.mpr hx')
    repeat' apply And.intro
    all_goals nlinarith
  simp only [gap,Bool.cond_true,abs_le]
  exact ⟨abs_nonneg _,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    by constructor <;> linarith⟩

theorem area_ok (ho : o.val e = 1) (hp : 0 ≤ i.val e) (hp' : i.val e ≤ 1)
    (hq : 0 ≤ j.val e) (hq' : j.val e ≤ 1) {s : Bool}
    (hd : d.val e = gap s (i.val e) (j.val e)) : Satisfies e (area s i j d) := by
  have hb := gap_bounds hp hp' hq hq' s
  cases s <;> simp only [area,Bool.cond_true,Bool.cond_false,okMore,okCons,okNil,and_true,
    okEq,q_smul,Quad.val,l_sub,l_add,l_smul,ho,hd,Nat.cast_ofNat]
  · refine ⟨⟨hb.1,sub_nonneg.mpr hb.2.1,by linarith [hb.2.2.1]⟩,?_⟩
    simp only [gap,Bool.cond_false]
    ring
  exact ⟨hb.1,sub_nonneg.mpr hb.2.1,by linarith [hb.2.2.1]⟩

end StatePeaks.Proof.PlanarProof.RayRows
