module

public import PeakReview.Proofs.CornerRanges

/-! Pack the chosen signs into the same six-bit index used by the polynomial. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Pivot

open Scalar Scalar.Pair

variable {d : Pair} {c : PivotCase} {side : ℤ} {ep : EndCase} {p k a b r u : ℝ}

theorem encode (h m e f w y : Bool) :
    ∃ j : Fin 64, cornerBit j.val 5 = pm h ∧ cornerBit j.val 4 = pm m ∧
      cornerBit j.val 3 = pm e ∧ cornerBit j.val 2 = pm f ∧ cornerBit j.val 1 = pm w ∧
      cornerBit j.val 0 = pm y := by
  obtain ⟨j,hj⟩ := (Poly.UnitCube.complete 6).2 ![h,m,e,f,w,y]
  refine ⟨j,?_,?_,?_,?_,?_,?_⟩
  · exact congrArg pm (congrFun hj 0)
  · exact congrArg pm (congrFun hj 1)
  · exact congrArg pm (congrFun hj 2)
  · exact congrArg pm (congrFun hj 3)
  · exact congrArg pm (congrFun hj 4)
  exact congrArg pm (congrFun hj 5)

def corner (a b r u : ℝ) (c : PivotCase) (side : ℤ) (p k : ℝ) (j : Fin 64) :=
  let sg := cornerBit j.val
  scalar a b r (2-(if c.first then b else a)) (signL c) (proj c side b) (ang c b u) p k
    (atH c a b (sg 5)) (atM c side b (sg 4)) (atFree c a (sg 3)) (atFree c b (sg 2))
    (atW c u (sg 1)) (atFree c u (sg 0))

theorem Named.corner_bad (H : Named d c ep p k) :
    ∃ j, corner d.a d.b d.r |d.r| c ep.side p k j < 0 := by
  obtain ⟨hh,hm,he,hf,hw,hy⟩ := H.ranges
  obtain ⟨h,m,e,f,w,y,h₀⟩ := corners H.neg hh hm he hf hw hy
  obtain ⟨j,h₁,h₂,h₃,h₄,h₅,h₆⟩ := encode h m e f w y
  have hc : 2-(if c.first then d.b else d.a) = d.cost c.first := by
    unfold Pair.cost Pair.c;split <;> rfl
  exact ⟨j,by dsimp only [corner];rwa [hc,h₁,h₂,h₃,h₄,h₅,h₆]⟩

def params (ep : EndCase) (a b u : ℝ) : ℝ × ℝ × ℝ :=
  match ep.kind with
  | .zero => (b,0,-a)
  | .one => (b,b,ep.sig*u-a)
  | .right => (u,ep.sig*(a+b),u)
  | .left => (u,ep.sig*(a-b),-u)
  | .center => (u,ep.sig*a,0)

theorem Named.params_eq (H : Named d c ep p k) :
    ∃ t : ℝ, 0 < t ∧ params ep d.a d.b |d.r| = (t,t*p,t*k) := by
  have hw := H.where_at
  have hl := H.line
  have hb : 0 < d.b := (H.domain.2.2.2.1 1).1
  have hu : 0 < |d.r| := (H.domain.2.2.2.1 2).1
  have hp := H.plus
  have ht := H.back
  have h₁ : (ep.sig:ℝ)*(d.a+d.b*k) = |d.r| *p := by rw [hl,←mul_assoc,ht]
  cases he : ep.kind <;> rw [he] at hw <;> dsimp only [whereAt] at hw <;>
    rw [params,he] <;> simp only [hw,mul_one,mul_neg_one,mul_zero,add_zero,←sub_eq_add_neg] at hl h₁ ⊢
  · exact ⟨_,hb,by simp;linarith⟩
  · exact ⟨_,hb,by simp [hp];linarith⟩
  · exact ⟨_,hu,by simp [h₁]⟩
  · exact ⟨_,hu,by simp [h₁]⟩
  exact ⟨_,hu,by simp [h₁]⟩

