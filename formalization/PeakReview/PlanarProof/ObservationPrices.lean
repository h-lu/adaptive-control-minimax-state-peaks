module
public import PeakReview.PlanarProof.ObservationInputs

/-! Polynomial costs on both axes. The sum of the two directed
inequalities cancels the signed center. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Observation
open Mesh Mesh.Dual Mesh.Dual.Directions Mesh.Normal Mesh.E4

theorem polarity_not (sg : Bool) (t : ℝ) : polarity (!sg) t = -polarity sg t := by
  cases sg <;> simp [polarity]

namespace Choice
variable {i : Fin 12} {p : Mix} {c : ℝ} {sg : Bool} (e : Choice i p c sg)
include e

theorem Gsingle :
    (2*(eta p*p.G)-1)*rayZ p ≤ area i p+(zeta p-zeta p* |p.v 1|)*rayV p ∧
    (2*(eta p*p.G)-1)*(1-rayZ p) ≤ area i p+(zeta p-zeta p* |p.v 1|)*(1-rayV p) :=
  RealRay.one_sided e.secondFull e.zUnit e.vUnit e.phys.second

theorem Rsingle :
    (2*(eta p*radius p)-1)*rayZ p ≤ area i p+(zeta p-zeta p* |p.v 0|)*rayV p ∧
    (2*(eta p*radius p)-1)*(1-rayZ p) ≤ area i p+(zeta p-zeta p* |p.v 0|)*(1-rayV p) :=
  RealRay.one_sided (e.full (abs_abs _)) e.zUnit e.vUnit le_rfl

theorem Rzero :
    eta p*radius p*rayZ p ≤ area i p+zeta p*rayV p ∧
    eta p*radius p*(1-rayZ p) ≤ area i p+zeta p*(1-rayV p) := by
  constructor
  · linarith only [e.H.left,e.K.left,congrArg (fun t => eta p*t*rayZ p) e.mean]
  · linarith only [e.H.right,e.K.right,congrArg (fun t => eta p*t*(1-rayZ p)) e.mean]

theorem costs_ok : Satisfies (vec i p c) (costs (situation i p)) := by
  simp only [costs,okCons,okNil,and_true,q_sub,q_smul,Quad.val,l_sub,l_smul,
    Nat.cast_ofNat,evalD,w,v,Z,g,r,F,G,T,gamma,m,w₁,a,b,o,Directions.V,Lin.val,Nat.reduceMod,vec]
  repeat' apply And.intro
  · linarith only [mul_le_mul_of_nonneg_left e.phys.first e.vUnit.pos.le,e.Rtop]
  · linarith only [e.Fcost.price]
  · linarith only [e.Fcost.left,e.Fcost.right]
  · linarith only [e.Gcost.left,e.Gcost.right]
  · linarith only [e.Gsingle.1,e.Gsingle.2]
  · linarith only [mul_le_mul_of_nonneg_left e.phys.g e.vUnit.pos.le]
  · linarith only [mul_le_mul_of_nonneg_left e.axis_gain e.vUnit.pos.le]

theorem limits_ok :
    Satisfies (vec i p c) (limits v z b (situation i p).D) ∧
    Satisfies (vec i p c) (limits w h a (situation i p).D) := by
  simp only [limits,okCons,okNil,and_true,q_sub,q_smul,Quad.val,l_sub,l_smul,
    Nat.cast_ofNat,evalD,w,h,v,z,Z,g,F,G,w₁,a,b,o,Lin.val,Nat.reduceMod,vec]
  repeat' apply And.intro
  · linarith only [e.Fcost.left]
  · linarith only [e.Gcost.left]
  · linarith only [e.Gsingle.1]
  · linarith only [e.Fcost.right]
  · linarith only [e.Gcost.right]
  · linarith only [e.Gsingle.2]

theorem directed :
    Satisfies (vec i p c) (supports sg v z b (situation i p).D) ∧
    Satisfies (vec i p c) (supports (sg == rel (situation i p)) w h a (situation i p).D) := by
  simp only [supports,boundH,okCons,okNil,and_true,q_sub,Quad.val,l_sub,l_smul,
    Nat.cast_ofNat,evalD,fullH,fullK,innerU,priceR,L,center_eq,polarity_not,
    w,h,v,z,Z,g,v₁,a,b,o,Lin.val,Nat.reduceMod,vec]
  repeat' apply And.intro
  · linarith only [e.H.left]
  · linarith only [e.K.left]
  · linarith only [e.Ucost.left]
  · linarith only [e.Rzero.1]
  · linarith only [e.Rsingle.1]
  · linarith only [e.H.right]
  · linarith only [e.K.right]
  · linarith only [e.Ucost.right]
  · linarith only [e.Rzero.2]
  · linarith only [e.Rsingle.2]

theorem choose_ok : Satisfies (vec i p c) (choice (situation i p)) := by
  have hu : inner p c + gainV p ≤ outer p c :=
    full_above e.phys.a.1 e.phys.b.1 (e.reduced e.magnitude) p.v
  have he := mul_le_mul_of_nonneg_left hu e.vUnit.pos.le
  unfold choice
  rw [okMore]
  constructor
  · simp only [okCons,okNil,and_true,q_sub,Quad.val,l_sub,l_smul,Nat.cast_ofNat,
      evalD,fullH,innerU,priceR,L,w,v,F,r,Z,v₁,a,b,o,Lin.val,Nat.reduceMod,vec]
    repeat' apply And.intro
    · linarith only [mul_le_mul_of_nonneg_left e.phys.first e.vUnit.pos.le]
    · linarith only [he]
    · linarith only [e.Ucost.top]
    · linarith only [e.Rzero.1,e.Rzero.2]
    · linarith only [e.Rsingle.1,e.Rsingle.2]
  have ht := e.selected
  by_cases hd : i.val/4 = 1 <;>
    simp only [situation,hd,decide_true,decide_false,Bool.cond_true,Bool.cond_false,
      ite_true,ite_false,okCons,okNil,and_true,Quad.val,l_sub,l_smul,Nat.cast_ofNat,
      fullH,fullK,innerU,F,r,Lin.val,Nat.reduceMod,vec] at ht ⊢
  · linarith only [mul_le_mul_of_nonneg_left ht e.vUnit.pos.le]
  constructor <;> linarith only [he,mul_le_mul_of_nonneg_left ht e.vUnit.pos.le]

end Choice
end StatePeaks.Proof.PlanarProof.Observation
