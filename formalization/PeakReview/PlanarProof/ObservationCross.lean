module
public import PeakReview.PlanarProof.ObservationInputs

/-! Sign-sensitive coefficient and determinant constraints. The
projection values are exact on this real domain. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Observation
open Mesh Mesh.Dual Mesh.Dual.Directions Mesh.Normal Mesh.E4

theorem coefficient_ok {e : Dual.Point} {j : Lin} {d : Bool} {x : ℝ}
    (ha : 0 ≤ a.val e) (hb : 0 ≤ b.val e) (hl : 0 ≤ x) (hu : x ≤ 1)
    (he : j.val e = |signal d (a.val e) (b.val e) x|) :
    Satisfies e (coefficient d (decide (1/2 ≤ x)) j) := by
  have ht := abs_le.mp he.ge
  have h₁ := mul_nonneg ha hl
  have h₂ := mul_nonneg hb (sub_nonneg.mpr hu)
  cases d <;> by_cases hm : 1/2 ≤ x <;>
    simp [coefficient,big,hm,-one_div,okCons,okNil,Quad.val,l_sub,l_add,l_smul,signal] at ht ⊢
  all_goals repeat' apply And.intro
  all_goals nlinarith only [ht.1,ht.2,h₁,h₂,ha,hb,hm]

namespace Choice
variable {i : Fin 12} {p : Mix} {c : ℝ} {sg : Bool} (e : Choice i p c sg)
include e

theorem cross_ok : Satisfies (vec i p c) (crossRows (situation i p).D) := by
  have hz := e.zUnit
  have hv := e.vUnit
  have h₁ : tracks (posBit i.val 1) p.a p.b (rayZ p) (zeta p*gainZ p-1/2048) := by
    rw [tracks,sub_add_cancel]
    exact (hz.project p.a p.b).symm.le
  have h₂ : tracks (posBit i.val 0) p.a p.b (rayV p) (eta p*gainV p-1/2048) := by
    rw [tracks,sub_add_cancel]
    exact (hv.project p.a p.b).symm.le
  have hh := gap_caps hv.lo hv.hi hz.lo hz.hi h₂ h₁
  simp only [sub_add_cancel] at hh
  have hd := gap_bounds (posBit i.val 0 == posBit i.val 1) hv.lo hv.hi hz.lo hz.hi
  have hm := mul_nonneg (sub_nonneg.mpr e.phys.a.2) (sub_nonneg.mpr hd.hi)
  have hn := mul_nonneg (sub_nonneg.mpr e.phys.b.2) (sub_nonneg.mpr hd.hi)
  have ha := mul_nonneg e.phys.a.1 hd.lo
  have hb := mul_nonneg e.phys.b.1 hd.lo
  simp only [crossRows,okCons,okNil,and_true,q_sub,Quad.val,l_sub,evalD,w,h,z,v,g,r,a,b,o,
    Lin.val,Nat.reduceMod,vec,area]
  repeat' apply And.intro
  all_goals linarith only [hh.1,hh.2,hm,hn,ha,hb]

theorem projections :
    Satisfies (vec i p c) (RayRows.proj (situation i p).plusZ z g) ∧
    Satisfies (vec i p c) (RayRows.proj (situation i p).plusV v r) ∧
    Satisfies (vec i p c) (coefficient (situation i p).plusZ (situation i p).majorZ g) ∧
    Satisfies (vec i p c) (coefficient (situation i p).plusV (situation i p).majorV r) ∧
    Satisfies (vec i p c) (RayRows.area (rel (situation i p)) v z (situation i p).D) ∧
    Satisfies (vec i p c) (Middle.extra (rel (situation i p)) (situation i p).majorV
      (situation i p).majorZ v z (situation i p).D) := by
  have hz := e.zUnit
  have hv := e.vUnit
  have ha := e.phys.a
  have hb := e.phys.b
  let E := vec i p c
  have ho : o.val E = 1 := rfl
  have hz' := hz.project p.a p.b
  have hv' := hv.project p.a p.b
  have hu := evalD (i := i) (p := p) (c := c)
  exact ⟨RayRows.proj_ok (i := z) (j := g) (s := posBit i.val 1) ho ha.1 ha.2 hb.1 hb.2 hz.lo hz.hi hz',
    RayRows.proj_ok (i := v) (j := r) (s := posBit i.val 0) ho ha.1 ha.2 hb.1 hb.2 hv.lo hv.hi hv',
    coefficient_ok (e := E) (d := posBit i.val 1) (j := g) ha.1 hb.1 hz.lo hz.hi hz',
    coefficient_ok (e := E) (d := posBit i.val 0) (j := r) ha.1 hb.1 hv.lo hv.hi hv',
    RayRows.area_ok (i := v) (j := z) (s := rel (situation i p)) ho hv.lo hv.hi hz.lo hz.hi hu,
    (Middle.wide (p := v) (q₀ := z) (same := rel (situation i p)) ho hv.lo hv.hi hz.lo hz.hi hu).1⟩

end Choice
end StatePeaks.Proof.PlanarProof.Observation
