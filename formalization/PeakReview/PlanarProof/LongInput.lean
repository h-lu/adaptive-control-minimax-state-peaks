module

public import PeakReview.PlanarProof.LongPrices

/-! Converting the failure of (E.7), the length inequalities, and
both pairs of widths into polynomial constraints. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Long.Event
open Plane Plane.Terminal Mesh Mesh.Dual Mesh.Dual.Directions Mesh.Normal

variable {i : Fin 32} {p : Later} (E : Event i p)
include E

theorem obj : 0 ≤ objective.val (vec p) := by
  have hb := lt_of_not_ge (show ¬ _ ≤ _ from E.bad)
  simp only [objective,q_sub,q_smul,Quad.val,l_sub,l_smul,a,b,s,Directions.F,G,
    X,o,t,Lin.val,Nat.reduceMod,Nat.cast_ofNat,vec]
  linarith only [mul_lt_mul_of_pos_left hb E.xUnit.pos]

theorem ratios_ok : Satisfies (vec p) ratios := by
  simp only [ratios,okMore,okEq,q_sub,Quad.val,l_sub,W,v₁,w₁,Q,x₁,y₁,v,x,
    Directions.V,q,Z,X,t,Lin.val,Nat.reduceMod,vec]
  have hv := E.vUnit.sum
  have hx := E.xUnit.sum
  repeat' apply And.intro
  · rw [oneNorm];ring
  · rw [oneNorm];ring
  · linarith only [congrArg (fun l => az p * |p.v 0| * l) hv]
  · linarith only [congrArg (fun l => av p * |p.x 0| * l) hx]
  · linarith only [congrArg (fun l => p.q * az p * l) hv]
  · linarith only [congrArg (fun l => p.q * av p * l) hx]
  · ring

theorem lenV' : 1 ≤ oneNorm p.v := by
  have h : 0 < 2/p.q := div_pos (by norm_num) E.H.qpos
  linarith only [h,E.limits.2]

theorem widths_ok : Satisfies (vec p) widths₀ := by
  have hz := E.zUnit
  have hv := E.vUnit
  have hx := E.xUnit
  have ht := laterWidths _ _ E.domain
  simp only [widths₀,okCons,okNil,and_true,Quad.val,l_sub,l_smul,Nat.cast_ofNat,
    W,Z,Q,Directions.V,g,m,n₂,Directions.H,r,J,t,s,o,v₁,w₁,Lin.val,Nat.reduceMod,vec]
  repeat' apply And.intro
  · linarith only [mul_le_mul_of_nonneg_left E.lenV' hz.pos.le]
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left E.qx hv.pos.le)
  · linarith only [mul_le_mul_of_nonneg_left E.H.g1 hz.pos.le]
  · linarith only [mul_le_mul_of_nonneg_left (E.zWidth 0).2.1 hz.pos.le]
  · linarith only [mul_le_mul_of_nonneg_left (E.zWidth 1).2.1 hz.pos.le]
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left ht.2.1 hv.pos.le)
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left ht.1 hz.pos.le)
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (E.vWidth 0).2.1 hv.pos.le)
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (E.vWidth 1).2.1 hv.pos.le)
  · linarith only [mul_le_mul_of_nonneg_left E.H.s hx.pos.le]
  · linarith only [hz.sum,mul_le_mul_of_nonneg_left (E.zWidth 0).2.2 hz.pos.le]
  · linarith only [hz.sum,mul_le_mul_of_nonneg_left (E.zWidth 1).2.2 hz.pos.le]

theorem input_ok : Satisfies (vec p) longInput := by
  have hz := E.zUnit
  have hv := E.vUnit
  have ht := hz.project p.a p.b
  have he := mul_le_mul_of_nonneg_left E.entry hz.pos.le
  have hu := hz.sum
  have hp : |p.a*(vec p 1)- (bif posBit i.val 2 then p.b*(1-vec p 1)
      else -(p.b*(1-vec p 1)))| ≥ |p.a*(vec p 1)-p.b*(1-vec p 1)| := by
    cases posBit i.val 2
    · simp only [Bool.cond_false,sub_neg_eq_add,abs_le,
        abs_of_nonneg (add_nonneg (mul_nonneg E.H.a hz.lo) (mul_nonneg E.H.b (sub_nonneg.mpr hz.hi)))]
      constructor <;> linarith only [mul_nonneg E.H.a hz.lo,mul_nonneg E.H.b (sub_nonneg.mpr hz.hi)]
    exact le_rfl
  rw [← ht] at hp
  change |p.a*(vec p 1)-p.b*(1-vec p 1)| ≤ az p*p.g at hp
  rw [← hz.snd] at hp
  have ha := abs_le.mp hp
  simp only [longInput,okCons,okNil,and_true,Quad.val,q_sub,q_smul,l_sub,l_smul,
    Nat.cast_ofNat,q,Z,W,o,v₁,g,a,z,b,h,Directions.V,Lin.val,Nat.reduceMod,vec]
  have hh := hz.snd
  simp only [vec] at ha hh
  repeat' apply And.intro
  · linarith only [E.zHigh]
  · linarith only [mul_le_mul_of_nonneg_left E.lenLow hz.pos.le]
  · linarith only [he,hu,congrArg (fun l => p.b*l) hh]
  · linarith only [he,hu,ha.2]
  · linarith only [he,hu,ha.1,congrArg (fun l => p.b*l) hh]
  · have hq := mul_nonneg (mul_pos hz.pos hv.pos).le E.H.qpos.le
    linarith only [mul_le_mul_of_nonneg_left E.lenV hq,
      congrArg (fun l => p.q*av p*l) hz.sum,congrArg (fun l => p.q*az p*l) hv.sum]

end StatePeaks.Proof.PlanarProof.Long.Event
