module

public import PeakReview.Proofs.WidthRows

/-! Full and half action charges. The same upper endpoints are used for the input bound and the unpaired slab support. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


variable {R S p q a b r s : ℝ} {k j f l : ℤ} {pos : Bool}


structure Charge (k : ℤ) (a : ℝ) : Prop where
  actual : 0 ≤ k
  bound : k ≤ N₀
  cap : (k:ℝ) / M₀ ≤ a + 1/20000

theorem Action.full_cost (h : Action A a) : Charge (N₀-A.lo) (1-a) := by
  refine ⟨sub_nonneg.mpr (h.le.trans h.cap),sub_le_self _ h.lo,?_⟩
  rw [Int.cast_sub]
  norm_num only [tScale,Int.cast_ofNat]
  linarith only [h.tight]

theorem Action.half_cost (h : Action A a) : Charge (N₀-A.lo/2) (1-a/2) := by
  refine ⟨sub_nonneg.mpr ((Int.ediv_le_self 2 h.lo).trans (h.le.trans h.cap)),
    sub_le_self _ (Int.ediv_nonneg h.lo (by decide)),?_⟩
  rw [Int.cast_sub]
  norm_num only [tScale,Int.cast_ofNat]
  linarith only [h.tight,downTwo A.lo]

theorem Charge.unit : Charge N₀ 1 :=
  ⟨by decide,le_rfl,by norm_num [tScale]⟩

theorem Charge.hi (ha : Charge k a) (h : Axis I R p) (hR : 0 < R) :
    (k:ℝ)*I.hi/M₀ ≤ (a+1/20000)*(R*p) := by
  rw [mul_div_right_comm]
  exact mul_le_mul ha.cap (h.lift hR) (nonneg h.hi)
    ((div_nonneg (nonneg ha.actual) (by norm_num : (0:ℝ) ≤ M₀)).trans ha.cap)

theorem box_estimate (hp : View P R p) (ha : Charge k a) (hb : Charge j b) :
    (roundUp (k*P.x.hi+j*P.y.hi) N₀:ℝ) ≤ R*(a*p+b*(1-p))+R/20000+1 := by
  have h := upScale (k*P.x.hi+j*P.y.hi)
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,add_div] at h
  linarith only [h,ha.hi hp.x hp.pos,hb.hi hp.y hp.pos]

theorem proj_max (ha : Action A a) (hb : Action B b) (hp : View P R p)
    (h : k = (projectionI N₀ A B P j).lo) :
    (k:ℝ) ≤ R*(a*p + b*(1-p)) := by
  have ha₁ := mul_nonneg ha.lo hp.x.lo
  have ha₂ := mul_le_mul ha.le hp.x.le hp.x.lo (ha.lo.trans ha.le)
  have hb₁ := mul_nonneg hb.lo hp.y.lo
  have hb₂ := mul_le_mul hb.le hp.y.le hp.y.lo (hb.lo.trans hb.le)
  have he : k ≤ (A.hi*P.x.hi+B.hi*P.y.hi)/N₀ := by
    rw [h]
    apply Int.ediv_le_ediv (by decide)
    simp only [absI,minusI,signedI,negI]
    split <;> dsimp only [negI] <;> omega
  have ht := (Int.cast_le (R := ℝ) |>.mpr he).trans (floor_le (by decide : 0 < N₀) _)
  simp only [tScale,Int.cast_ofNat,Int.cast_add,Int.cast_mul,ha.val,hb.val] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (hp.x.lift hp.pos) ha.a0,
    mul_le_mul_of_nonneg_left (hp.y.lift hp.pos) hb.a0]

