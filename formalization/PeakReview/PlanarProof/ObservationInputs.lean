module
public import PeakReview.PlanarProof.ObservationFits

/-! Exact input rows, ratio identities, and the two relaxations of a
strict violation. Parameter bounds are applied before eliminating q. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Observation
open Mesh Mesh.Dual Mesh.Dual.Directions Mesh.Normal Mesh.E4

theorem major_eq {e : Dual.Point} {p : Lin} {s : Bool} {u : StatePeaks.Point} {t : ℝ}
    (ho : o.val e = 1) (hv : RealRay.Unit u s t (p.val e)) :
    (Directions.axis (decide (1/2 ≤ p.val e)) p).val e = t*‖u‖ := by
  rw [norm_max,mul_max_of_nonneg _ _ hv.pos.le,hv.fst,hv.snd]
  by_cases h : 1/2 ≤ p.val e
  · simp only [Directions.axis,decide_eq_true h,Bool.cond_true,max_eq_left (by linarith : 1-p.val e ≤ p.val e)]
  simp only [Directions.axis,decide_eq_false h,Bool.cond_false,l_sub,ho,max_eq_right (by linarith : p.val e ≤ 1-p.val e)]

namespace Choice
variable {i : Fin 12} {p : Mix} {c : ℝ} {sg : Bool} (e : Choice i p c sg)
include e

theorem ratios : Satisfies (vec i p c) balance := by
  have hv := e.vUnit
  have hu := hv.sum
  have ht := hv.snd
  have hw : vec i p c 21 + vec i p c 22 = zeta p*oneNorm p.v := (mul_add _ _ _).symm
  simp only [balance,okMore,okEq,q_sub,Quad.val,l_sub,l_smul,Nat.cast_ofNat,
    fullH,fullK,T,priceR,gamma,Directions.V,L,v₁,w₁,m,w,v,Z,o,t,g,q,Lin.val,Nat.reduceMod,vec]
  have ht' : zeta p* |p.v 0|+zeta p* |p.v 1| = zeta p*oneNorm p.v := hw
  simp only [rayV,ht'] at ht ⊢
  repeat' apply And.intro
  · linarith only [congrArg (fun x => zeta p*x) hu]
  · linarith only [congrArg (fun x => zeta p* |p.v 0| * x) hu]
  · ring
  · linarith only [congrArg (fun x => zeta p*x) ht]
  · linarith only [congrArg (fun x => zeta p*gainZ p*x) hu]
  · ring
  · linarith only [congrArg (fun x => eta p*x) e.mean]

theorem inputs_ok : Satisfies (vec i p c) (inputs (situation i p)) := by
  have hz := e.zUnit
  have hv := e.vUnit
  have h₁ : (Directions.axis (situation i p).majorZ z).val (vec i p c) = zeta p*‖p.z‖ :=
    major_eq (e := vec i p c) (p := z) rfl hz
  have h₂ : (Directions.axis (situation i p).majorV v).val (vec i p c) = eta p*‖p.v‖ :=
    major_eq (e := vec i p c) (p := v) rfl hv
  have hd := abs_le.mp (Corner.proj_le e.phys.a.1 e.phys.b.1 p.z)
  change -gainZ p ≤ _ ∧ _ ≤ gainZ p at hd
  have he := mul_le_mul_of_nonneg_left e.left hz.pos.le
  have hu := hz.snd
  have hs := mul_le_mul_of_nonneg_left e.phys.vlen hz.pos.le
  rw [oneNorm] at hs
  simp only [z] at h₁
  simp only [inputs,h₁,h₂,okCons,okNil,and_true,q_sub,q_smul,Quad.val,l_sub,
    l_smul,Nat.cast_ofNat,T,Directions.V,Z,g,r,v₁,w₁,h,a,b,z,o,Lin.val,Nat.reduceMod,vec]
  simp only [rayZ] at hu ⊢
  repeat' apply And.intro
  · linarith only [mul_le_mul_of_nonneg_left e.phys.g hz.pos.le]
  · linarith only [mul_le_mul_of_nonneg_left (e.phys.r.trans e.phys.q.2) hv.pos.le]
  · linarith only [mul_le_mul_of_nonneg_left e.phys.zlo hz.pos.le]
  · linarith only [mul_le_mul_of_nonneg_left e.phys.zhi hz.pos.le]
  · linarith only [mul_le_mul_of_nonneg_left e.phys.vlo hv.pos.le]
  · linarith only [he,hz.sum,congrArg (fun x => p.b*x) hu]
  · linarith only [mul_le_mul_of_nonneg_left e.phys.right hz.pos.le,hz.sum]
  · linarith only [he,hz.sum,mul_le_mul_of_nonneg_left hd.2 hz.pos.le]
  · linarith only [he,hz.sum,mul_le_mul_of_nonneg_left hd.1 hz.pos.le,congrArg (fun x => 2*p.b*x) hu]
  · linarith only [hs]

theorem obj : 0 ≤ objective₁.val (vec i p c) := by
  have hb : 2+(2-p.a-p.b)*p.q < p.a*(p.F-gainV p)+p.b*p.G := lt_of_not_ge e.bad
  simp only [objective₁,q_sub,Quad.val,l_sub,l_smul,Nat.cast_ofNat,a,b,r,F,G,T,t,o,
    Directions.V,Lin.val,Nat.reduceMod,vec]
  linarith only [mul_lt_mul_of_pos_left hb e.vUnit.pos]

theorem param_ok : Satisfies (vec i p c) (parameter (situation i p).later) := by
  have hp := e.phys
  have hv := e.vUnit
  have hh : 2+(2-p.a-p.b)*p.q < p.a*(p.F-gainV p)+p.b*p.G := lt_of_not_ge e.bad
  have h₀ : 0 ≤ 2-p.a-p.b := by linarith only [hp.a.2,hp.b.2]
  have hl := mul_le_mul_of_nonneg_left hp.q.1 hv.pos.le
  have hu := mul_le_mul_of_nonneg_left hp.q.2 hv.pos.le
  have hr := mul_le_mul_of_nonneg_left hp.r hv.pos.le
  unfold parameter
  rw [okMore]
  constructor
  · simp only [okCons,okNil,and_true,q_sub,q_smul,Quad.val,l_sub,l_smul,Nat.cast_ofNat,
      a,b,r,F,G,T,t,o,Directions.V,Lin.val,Nat.reduceMod,vec]
    repeat' apply And.intro
    · linarith only [mul_lt_mul_of_pos_left hh hv.pos,mul_le_mul_of_nonneg_left hl h₀]
    · linarith only [mul_lt_mul_of_pos_left hh hv.pos,mul_le_mul_of_nonneg_left hr h₀]
    · linarith only [hr]
    · linarith only [hu]
    · linarith only [hl]
  have h₁ := sub_nonneg.mpr hp.q.1
  have h₂ := sub_nonneg.mpr hp.q.2
  by_cases he : i.val/4 = 1
  · have hR := e.Rlong he
    have ht : 0 ≤ 3/14-eta p := by linarith only [hR,e.Rtop]
    have hw : 2 ≤ (radius p-2)*p.q := by
      apply (div_le_iff₀ (by linarith only [hp.q.1] : 0 < p.q)).mp
      linarith only [(regions e.domain).2.2.1 he]
    simp only [situation,decide_eq_true he,Bool.cond_true,okCons,okNil,and_true,
      q_sub,Quad.val,l_sub,l_smul,Nat.cast_ofNat,q,T,t,o,priceR,L,Directions.V,Lin.val,Nat.reduceMod,vec]
    repeat' apply And.intro
    · linarith only [mul_nonneg ht h₂]
    · linarith only [mul_nonneg ht h₁]
    · linarith only [mul_le_mul_of_nonneg_left hw hv.pos.le]
    · linarith only [hR]
  have ht := sub_nonneg.mpr e.etaTop
  simp only [situation,decide_eq_false he,Bool.cond_false,okCons,okNil,and_true,
    Quad.val,l_sub,l_smul,Nat.cast_ofNat,q,T,t,o,Directions.V,Lin.val,Nat.reduceMod,vec]
  constructor
  · linarith only [mul_nonneg ht h₂]
  · linarith only [mul_nonneg ht h₁]

end Choice
end StatePeaks.Proof.PlanarProof.Observation
