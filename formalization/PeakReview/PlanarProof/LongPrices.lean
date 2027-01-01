module

public import PeakReview.PlanarProof.LongEvent

/-! Support bounds for the long domains. The quantities R and S only
minorize the true radii. In particular they need not be positive. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Long
open Plane Plane.Terminal Plane.Cuts Mesh Mesh.Dual Mesh.Dual.Directions Mesh.Normal

def gapD (i : Fin 32) (p : Later) :=
  gap (posBit i.val 1 == posBit i.val 2) (vec p 2) (vec p 1)
def gapY (i : Fin 32) (p : Later) :=
  gap (posBit i.val 0 == posBit i.val 1) (vec p 3) (vec p 2)

variable {i : Fin 32} {p : Later}
namespace Event
variable (E : Event i p)
include E

theorem evalD : (situation i p).D.val (vec p) = gapD i p :=
  eval_det (e := vec p) (p := v) (q := z) (j := 25) (same := posBit i.val 1 == posBit i.val 2)
    (E.vUnit.cross_eq E.zUnit)
theorem evalY : (situation i p).Y.val (vec p) = gapY i p :=
  eval_det (e := vec p) (p := x) (q := v) (j := 27) (same := posBit i.val 0 == posBit i.val 1)
    (E.xUnit.cross_eq E.vUnit)

theorem radSlab (j : Fin 2) :
    radiusV p j ≤ supportAt p.v p.z 0 1 1 (widthZ p j) := by
  fin_cases j
  · have ht := (E.H.beta_radius .first (by decide)).trans (min_le_left ..)
    simpa [capSupport,StatePeaks.relaxed,caps,slabWidth,Family.row,supportAt] using ht
  have ht := (E.H.beta_radius .second (by decide)).trans (min_le_left ..)
  simpa [capSupport,StatePeaks.relaxed,caps,slabWidth,Family.row,supportAt] using ht

theorem costRad (j : Fin 2) {f : ℝ}
    (he : f = av p* |p.x j| - av p*p.q + 2*(av p*widthV p j)) :
    RealRay.SlabCost (vec p 2) (vec p 1) (gapD i p) f 1 1 (az p * widthZ p j) ∧
    (2*f-1)*(vec p 1) ≤ gapD i p+(az p-az p* |p.v j|)*(vec p 2) ∧
    (2*f-1)*(1-vec p 1) ≤ gapD i p+(az p-az p* |p.v j|)*(1-vec p 2) := by
  rw [show f = av p*(|p.x j|-p.q+2*widthV p j) by rw [he]; ring]
  have ht := (E.vWidth j).2.2
  have hm : (sliced p.z |p.v j| 1 1 1).Nonempty :=
    exists_row (by norm_num) (by norm_num) (by norm_num) (abs_nonneg _)
      (by simpa only [one_mul,add_assoc,oneNorm] using E.vTop j)
  exact ⟨RealRay.zero_price (RealRay.zero_mem (by norm_num) (by norm_num) (E.zWidth j).1)
    E.zUnit E.vUnit (ht.trans (E.radSlab j)),
    RealRay.one_sided hm E.zUnit E.vUnit (ht.trans_eq (E.H.single_radius E.single j p.v))⟩

theorem costF : RealRay.SlabCost (vec p 3) (vec p 2) (gapY i p) (vec p 10)
    (1-p.a/2) (1-p.b/2) (av p*(widthV p 0-p.r/2)) := by
  have hb := E.H.relaxed .star (signed_member abs_one (E.H.active_sub _ E.H.center)
      (E.H.active_sub _ E.H.lower.1) (fun _ => rfl))
  have hw := (laterWidths _ _ E.domain).2.2.2.2.1
  have hf : sep 1 p.p p.u ∈ sliced p.v 0 (1-p.a/2) (1-p.b/2) (widthV p 0-p.r/2) := by
    refine ⟨hb.1,hb.2.1,?_⟩
    rw [sub_zero,signed_value abs_one]
    exact hw
  have hs := Slab.central hf p.x
  rw [signed_value abs_one] at hs
  exact RealRay.zero_price ⟨_,hf⟩ E.vUnit E.xUnit hs

theorem costG : RealRay.SlabCost (vec p 3) (vec p 2) (gapY i p) (vec p 11)
    1 1 (av p * widthV p 1) := by
  have hb := E.H.relaxed .second (signed_member abs_one (E.H.active_sub _ E.H.member)
      (E.H.active_sub _ E.H.upper.1) (by simp))
  have hf : sep 1 p.l p.k ∈ sliced p.v 0 1 1 (widthV p 1) := by
    refine ⟨hb.1,hb.2.1,?_⟩
    rw [sub_zero,signed_value abs_one]
    exact (laterWidths _ _ E.domain).2.2.2.2.2.1
  have hs := Slab.central hf p.x
  rw [signed_value abs_one] at hs
  exact RealRay.zero_price ⟨_,hf⟩ E.vUnit E.xUnit hs

theorem prices_ok : Satisfies (vec p) (prices (situation i p)) := by
  have h₁ := E.costRad 0 (f := R.val (vec p)) (by
    simp only [R,l_sub,l_add,l_smul,Nat.cast_ofNat];rfl)
  have h₂ := E.costRad 1 (f := S.val (vec p)) (by
    simp only [S,l_sub,l_add,l_smul,Nat.cast_ofNat];rfl)
  have h₃ := E.costF
  have h₄ := E.costG
  simp only [prices,measures,separation,okMore,okCons,okNil,and_true,q_sub,q_smul,
    Quad.val,l_sub,l_smul,Nat.cast_ofNat,E.evalD,E.evalY,w,h,y,v,x,z,o,m,n₂,v₁,w₁,
    a,b,Directions.F,G,Directions.H,J,Z,r,Lin.val,Nat.reduceMod]
  simp only [vec] at h₁ h₂ h₃ h₄ ⊢
  repeat' apply And.intro
  · linarith only [h₁.1.price]
  · linarith only [h₂.1.price]
  · linarith only [h₃.price]
  · linarith only [h₁.1.left]
  · linarith only [h₂.1.left]
  · linarith only [h₁.2.1]
  · linarith only [h₂.2.1]
  · linarith only [h₁.1.right]
  · linarith only [h₂.1.right]
  · linarith only [h₁.2.2]
  · linarith only [h₂.2.2]
  · linarith only [h₃.left]
  · linarith only [h₄.left]
  · linarith only [h₃.right]
  · linarith only [h₄.right]

end Event
end StatePeaks.Proof.PlanarProof.Long
