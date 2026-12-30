module

public import PeakReview.Proofs.Enclose

/-! Endpoint tests for an affine function of the two disturbance parameters. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Passive

variable {a b h m e f A B C F J X Y Z U W R M L T : ℝ}

theorem affine {x y p q t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : x ≤ q) (hy : y ≤ q) (he : p ≤ (1-t)*x+t*y) : p ≤ q := by
  exact he.trans ((add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hy ht)).trans (le_of_eq (by ring)))

theorem endpoints (hB : 0 < B) (hJ : 0 ≤ J)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hm : R/2 ≤ M) (hm' : M ≤ 1-R/2)
    (hz : B*Z ≤ b+a*M+L*R)
    (hx : X ≤ 1+J*Z+C*(R/b)-R/2-M)
    (h₀ : B+J*b ≤ 3) (h₁ : J*(b+a) ≤ 3)
    (h₂ : J*(b+a/2+L)+C*(B/b) ≤ 3) : B*X ≤ 3 := by
  have he : B*X ≤ B+J*b+(J*a-B)*M+(J*L+C*(B/b)-B/2)*R := by
    have h := mul_le_mul_of_nonneg_left hx hB.le
    have h' := mul_le_mul_of_nonneg_left hz hJ
    linarith [show B*(C*(R/b))=C*(B/b)*R by ring]
  rcases le_total (J*a) B with hp|hp
  · exact affine hr hr' h₀ h₂ (by
      linarith [mul_le_mul_of_nonpos_left hm (sub_nonpos.mpr hp)])
  exact affine hr hr' h₁ h₂ (by
    linarith [mul_le_mul_of_nonneg_left hm' (sub_nonneg.mpr hp)])

structure Steep (b A h m e f : ℝ) : Prop where
  pos : 0 < b
  top : b ≤ 1
  nonneg : 0 ≤ A
  small : A < 1
  h1 : h ≤ 1-A*b/2
  ml : -1+b/2 ≤ m
  mh : m ≤ 1-b/2
  e1 : e ≤ 1
  f1 : f ≤ 1
  steep : 2-b+A*b/2 < h+f

structure Reduced (b A h m e f F B : ℝ) : Prop extends Steep b A h m e f where
  slope : F = f+A*m
  factor : B = b*(e+A*h-A*F)
  positive : 0 < B

theorem Steep.low (s : Steep b A h m e f) : 1-b+A*b < f := by linarith [s.steep,s.h1]
theorem Steep.high (s : Steep b A h m e f) : 1-b+A*b/2 < h := by linarith [s.steep,s.f1]
theorem Steep.Flow (s : Steep b A h m e f) : 0 ≤ f+A*m := by
  linarith [s.low,mul_le_mul_of_nonneg_left s.ml s.nonneg,mul_nonneg s.nonneg s.pos.le,
    mul_nonneg (sub_nonneg.mpr s.small.le) (sub_nonneg.mpr s.top)]

theorem Steep.Fhigh (s : Steep b A h m e f) : f+A*m ≤ 2-b+A*b/2 := by
  linarith [s.f1,mul_le_mul_of_nonneg_left s.mh s.nonneg,
    mul_nonneg (sub_nonneg.mpr s.small.le) (sub_nonneg.mpr s.top)]

theorem Reduced.tight (s : Reduced b A h m e f F B) : B/b ≤ 1+A*(1-A*b/2)-A*F := by
  rw [s.factor,mul_div_cancel_left₀ _ s.pos.ne']
  linarith [s.e1,mul_le_mul_of_nonneg_left s.h1 s.nonneg]

theorem Reduced.coarse (s : Reduced b A h m e f F B) : B/b ≤ 2 := by
  have hF : 0 ≤ F := s.slope.symm ▸ s.Flow
  linarith [s.tight,s.small,mul_nonneg s.nonneg hF,mul_nonneg (sq_nonneg A) s.pos.le]

theorem Reduced.test (s : Reduced b A h m e f F B) (hJ : 0 ≤ J) (hJ' : J ≤ 2-b)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hm : R/2 ≤ M) (hm' : M ≤ 1-R/2)
    (hz : B*Z ≤ b+(A*b)*M+L*R)
    (hx : X ≤ 1+J*Z+C*(R/b)-R/2-M)
    (h₂ : J*(b+A*b/2+L)+C*(B/b) ≤ 3) : B*X ≤ 3 := by
  apply endpoints s.positive hJ hr hr' hm hm' hz hx _ _ h₂
  · have he := (div_le_iff₀ s.pos).mp s.coarse
    nlinarith [s.top,mul_le_mul_of_nonneg_right hJ' s.pos.le]
  have ht := mul_le_of_le_one_left s.pos.le s.small.le
  linarith [mul_le_mul_of_nonneg_left (show b+A*b ≤ 2*b by linarith) hJ,
    mul_le_mul_of_nonneg_right hJ' s.pos.le,sq_nonneg (1-b)]

