module

public import PeakReview.PlanarProof.LongPrices

/-! Both bounds concern one and the same half-difference. Eliminate
its two components simultaneously by the determinant identity. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Long
open Plane Plane.Terminal Plane.Cuts Mesh Mesh.Dual Mesh.Dual.Directions Mesh.Normal

def gapE (i : Fin 32) (p : Later) :=
  gap (posBit i.val 0 == posBit i.val 2) (vec p 3) (vec p 1)

theorem both {f x v z : StatePeaks.Point} {j m : ℝ}
    (hv : |f ⬝ᵥ v| ≤ j) (hz : |f ⬝ᵥ z| ≤ m) :
    |cross v z| * |f ⬝ᵥ x| ≤ |cross x z| * j + |cross x v| * m := by
  rw [← abs_mul,show cross v z*(f ⬝ᵥ x) = cross x z*(f ⬝ᵥ v) - cross x v*(f ⬝ᵥ z) by
    simp only [cross,dotProduct,Fin.sum_univ_two];ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hz (abs_nonneg _))

namespace Event
variable {i : Fin 32} {p : Later} (e : Event i p)
include e

theorem evalE : (situation i p).E.val (vec p) = gapE i p :=
  eval_det (e := vec p) (p := x) (q := z) (j := 26) (same := posBit i.val 0 == posBit i.val 2)
    (e.xUnit.cross_eq e.zUnit)

theorem sameRow {f : StatePeaks.Point} {j m a b : ℝ} (hv : |f ⬝ᵥ p.v| ≤ j)
    (hz : f ∈ sliced p.z 0 a b m) :
    RealRay.SlabCost (vec p 3) (vec p 1) (gapE i p) (ax p * |f ⬝ᵥ p.x|) a b (az p*m) ∧
    gapD i p * (ax p * |f ⬝ᵥ p.x|) ≤ gapE i p * (av p*j) + gapY i p * (az p*m) := by
  refine ⟨RealRay.zero_price ⟨_,hz⟩ e.zUnit e.xUnit (Slab.central hz p.x),?_⟩
  have hw := hz.2.2
  rw [sub_zero] at hw
  have hd := both (x := p.x) hv hw
  unfold gapD gapE gapY
  rw [← e.vUnit.cross_eq e.zUnit,← e.xUnit.cross_eq e.zUnit,← e.xUnit.cross_eq e.vUnit]
  linarith only [mul_le_mul_of_nonneg_left hd
    (mul_pos (mul_pos e.xUnit.pos e.vUnit.pos) e.zUnit.pos).le]

theorem together_ok : Satisfies (vec p) (together (situation i p)) := by
  have hf : sep 1 p.p p.u ∈ sliced p.z 0 (1-p.a/2) (1-p.b/2) (widthZ p 0-p.g/2) := by
    simpa [StatePeaks.relaxed,caps,slabWidth,Family.row] using e.H.relaxed .star
      (signed_member abs_one (e.H.active_sub _ e.H.center) (e.H.active_sub _ e.H.lower.1) (fun _ => rfl))
  have hg : sep 1 p.l p.k ∈ sliced p.z 0 1 1 (widthZ p 1) := by
    simpa [StatePeaks.relaxed,caps,slabWidth,Family.row] using e.H.relaxed .second
      (signed_member abs_one (e.H.active_sub _ e.H.member) (e.H.active_sub _ e.H.upper.1) (by simp))
  have hw := (laterWidths _ _ e.domain).2.2.2.2
  have h₁ := e.sameRow (j := widthV p 0-p.r/2) (by rw [signed_value abs_one];exact hw.1) hf
  have h₂ := e.sameRow (j := widthV p 1) (by rw [signed_value abs_one];exact hw.2.1) hg
  simp only [signed_value abs_one,vec] at h₁ h₂
  simp only [together,okCons,okNil,and_true,q_sub,q_smul,Quad.val,l_sub,l_smul,Nat.cast_ofNat,
    e.evalD,e.evalY,e.evalE,mr₂,hr₂,h,y,x,z,o,m,n₂,a,b,Directions.F,G,Directions.H,J,
    g,r,Lin.val,Nat.reduceMod,vec,Later.F,Later.G]
  repeat' apply And.intro
  · linarith only [h₁.1.left]
  · linarith only [h₂.1.left]
  · linarith only [h₁.1.right]
  · linarith only [h₂.1.right]
  · linarith only [h₁.2]
  · linarith only [h₂.2]

end Event
end StatePeaks.Proof.PlanarProof.Long
