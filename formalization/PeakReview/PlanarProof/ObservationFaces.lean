module
public import PeakReview.PlanarProof.ObservationPrices
public import PeakReview.PlanarProof.ObservationCross

/-! When both signs agree, use an active coordinate to improve the
linear bound by a product with the determinant. This requires strict
positivity only of the active coordinate, already supplied by attainment. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Observation
open Mesh Mesh.Dual Mesh.Dual.Directions Mesh.Normal Mesh.E4

theorem on_boundary {x y D J C : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hu : y ≤ 1)
    (hh : J < 1) (hd : D = |x-y|) (hc : -1 ≤ C) (he : J*y = D+C*x) :
    C ≤ 1 ∧ C ≤ J ∧ 0 ≤ J-C-D-C*(x-y) := by
  have ht : C ≤ 1 := by
    by_contra! hn
    linarith only [mul_lt_mul_of_pos_right hh hy,mul_le_mul_of_nonneg_right hn.le hx,
      (abs_le.mp hd.ge).1,he]
  have hl : C ≤ J := by
    apply le_of_mul_le_mul_right _ hy
    have hv := (le_abs_self _).trans_eq (show |-(C*(x-y))| = |C| *D by rw [abs_neg,abs_mul,hd])
    linarith only [he,hv,mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hc,ht⟩)
      (show 0 ≤ D by rw [hd];exact abs_nonneg _)]
  exact ⟨ht,hl,by linarith only [he,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hl)]⟩

variable {i : Fin 12} {p : Mix} {c : ℝ} {sg : Bool}

theorem sideRows_ok {j : Bool}
    (hc : zeta p*(1+polarity sg |p.v 0|) ≤ 1)
    (hh : zeta p*(1+polarity sg |p.v 0|) ≤ eta p*outer p c)
    (h : 0 ≤ eta p*outer p c-zeta p*(1+polarity sg |p.v 0|)-area i p -
      zeta p*(1+polarity sg |p.v 0|)*polarity (j == (situation i p).orderD) (area i p)) :
    Satisfies (vec i p c) (sideRows (situation i p) sg j) := by
  unfold sideRows
  cases he : rel (situation i p)
  · exact okNil
  cases ho : (j == (situation i p).orderD) <;>
    simp only [ho,polarity,Bool.cond_true,Bool.cond_false,okCons,okNil,and_true,q_sub,
      Quad.val,l_sub,evalD,center_eq,fullH,o,Lin.val,Nat.reduceMod,vec] at h ⊢ <;>
    exact ⟨sub_nonneg.mpr hc,sub_nonneg.mpr hh,by linarith only [h]⟩

theorem oriented (hr : rel (situation i p) = true) :
    area i p = |rayV p-rayZ p| ∧
    polarity (true == (situation i p).orderD) (area i p) = rayV p-rayZ p ∧
    polarity (false == (situation i p).orderD) (area i p) = (1-rayV p)-(1-rayZ p) := by
  change (posBit i.val 0 == posBit i.val 1) = true at hr
  by_cases h : rayZ p ≤ rayV p
  · simp [area,gap,situation,orderedPair,polarity,hr,h,abs_of_nonneg (sub_nonneg.mpr h)]
  simp [area,gap,situation,orderedPair,polarity,hr,h,abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]

namespace Choice
variable (e : Choice i p c sg)
include e

theorem lower : -1 ≤ zeta p*(1+polarity sg |p.v 0|) := by
  have hz := e.zUnit
  cases sg <;> simp only [polarity,Bool.cond_true,Bool.cond_false] <;>
    linarith only [hz.sum,hz.pos,mul_le_mul_of_nonneg_left e.top hz.pos.le,
      mul_nonneg hz.pos.le (abs_nonneg (p.v 0))]

theorem active : ∃ j : Fin 4, (if i.val/4 = 1 then j.val = 3 else j.val < 3) ∧
    Satisfies (vec i p c) (faces (situation i p) sg j.val) := by
  by_cases hd : i.val/4 = 1
  · exact ⟨3,by rw [ite_eq_left hd];decide,okNil⟩
  simp only [ite_eq_right hd]
  have ht : eta p*outer p c ≤ 1 := by linarith only [e.H.top]
  rcases ht.eq_or_lt with hh|hh
  · refine ⟨0,by decide,?_⟩
    change Satisfies (vec i p c) (equation (.line (priceH-o)))
    rw [okEq,Quad.val,l_sub,fullH,hh]
    exact sub_self _
  rcases e.H.face with h|⟨hy,h⟩|⟨hy,h⟩
  · linarith only [h,hh]
  · refine ⟨1,by decide,?_⟩
    change Satisfies (vec i p c) (faces _ _ 1)
    rw [faces,okMore]
    constructor
    · simp only [okEq,boundH,q_sub,Quad.val,evalD,center_eq,fullH,v,z,Lin.val,Nat.reduceMod,vec]
      linarith only [h]
    by_cases hr : rel (situation i p) = true
    · obtain ⟨hd,ho,_⟩ := oriented hr
      obtain ⟨hl,hu,hb⟩ := on_boundary e.vUnit.lo hy e.zUnit.hi hh hd e.lower (by linarith only [h])
      apply sideRows_ok hl hu
      rw [ho];exact hb
    simp [sideRows,hr,okNil]
  refine ⟨2,by decide,?_⟩
  change Satisfies (vec i p c) (faces _ _ 2)
  rw [faces,okMore]
  constructor
  · simp only [okEq,boundH,q_sub,Quad.val,l_sub,evalD,center_eq,fullH,w,Directions.h,v,z,o,
      Lin.val,Nat.reduceMod,vec]
    linarith only [h]
  by_cases hr : rel (situation i p) = true
  · obtain ⟨hd,_,ho⟩ := oriented hr
    have h' : area i p = |(1-rayV p)-(1-rayZ p)| := by
      rw [hd,show (1-rayV p)-(1-rayZ p) = -(rayV p-rayZ p) by ring,abs_neg]
    simp only [hr,show (sg == true) = sg by cases sg <;> rfl] at h
    obtain ⟨hl,hu,hb⟩ := on_boundary (sub_nonneg.mpr e.vUnit.hi) hy
      (sub_le_self _ e.zUnit.lo) hh h' e.lower (by linarith only [h])
    apply sideRows_ok hl hu
    rw [ho];exact hb
  simp [sideRows,hr,okNil]

end Choice
end StatePeaks.Proof.PlanarProof.Observation
