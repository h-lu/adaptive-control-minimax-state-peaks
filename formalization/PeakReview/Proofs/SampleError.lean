module

public import PeakReview.Proofs.DirectionRounding

/-! Projection error on a narrow cell. The samples can come from different contraction stages. -/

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


def signal (pos : Bool) (a b p : ℝ) : ℝ := a*p - (bif pos then b*(1-p) else -(b*(1-p)))

def tracks (pos : Bool) (a b p s : ℝ) := |signal pos a b p| ≤ s + 1/2048

theorem abs_lower (I : ZI) (hR : 524288 ≤ R) :
    (I.lo:ℝ)/(M₀*R) ≤ (((absI I).lo/N₀:ℤ):ℝ)/R + 1/524288 ∧
    -(I.hi:ℝ)/(M₀*R) ≤ (((absI I).lo/N₀:ℤ):ℝ)/R + 1/524288 := by
  have h₀ : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have h₁ : I.lo ≤ (absI I).lo := (le_max_left ..).trans (le_max_right ..)
  have h₂ : -I.hi ≤ (absI I).lo := (le_max_right ..).trans (le_max_right ..)
  have h := norm_floor (absI I).lo hR
  constructor
  · exact (div_le_div_of_nonneg_right (Int.cast_le.mpr h₁) (by positivity)).trans h
  exact (div_le_div_of_nonneg_right (by exact_mod_cast h₂) (by positivity)).trans h

theorem approximate (ha : Action A a) (hb : Action B b) (hp : View P R p)
    (h : k = (projectionI N₀ A B P j).lo) :
    0 ≤ k ∧ tracks P.pos a b p (k/R) := by
  let I := minusI ⟨A.lo*P.x.lo,A.hi*P.x.hi⟩ (signedI P.pos ⟨B.lo*P.y.lo,B.hi*P.y.hi⟩)
  change k = (absI I).lo/N₀ at h
  refine ⟨h.symm ▸ Int.ediv_nonneg (le_max_left ..) (by decide),?_⟩
  have ht := abs_lower I hp.large
  rw [← h] at ht
  have hx := ha.loss hp.x hp.pos hp.p1
  have hy := hb.loss hp.y hp.pos (by linarith only [hp.p0])
  have hx' := ha.ceiling hp.x
  have hy' := hb.ceiling hp.y
  rw [tracks,abs_le]
  cases hw : P.pos <;> simp only [I,minusI,signedI,negI,hw,Bool.false_eq_true,
    ite_false,ite_true,signal,Bool.cond_true,Bool.cond_false,Int.cast_sub,
    Int.cast_mul,Int.cast_neg,neg_div,sub_div] at ht ⊢
  all_goals constructor <;> linarith only [ht.1,ht.2,hx,hy,hx',hy']

namespace Small
variable (h : Small i c t u)
include h

theorem projZ : 0 ≤ u.S.w.g ∧
    tracks (posBit i.val 2) (costA u) (costB u) (zdir c) (u.S.w.g/zlen c) := by
  have e := approximate (j := N₀) h.actA h.actB h.viewZ h.zproj
  rw [h.zs.2.2] at e
  exact e

theorem projV : 0 ≤ u.S.r ∧
    tracks (posBit i.val 1) (costA u) (costB u) (vdir c) (u.S.r/vlen c) := by
  have e := approximate (j := u.S.q.hi) h.actA h.actB h.viewV h.vproj
  rw [h.vs.2.2] at e
  exact e

theorem projX : 0 ≤ u.s ∧
    tracks (posBit i.val 0) (costA u) (costB u) (xdir c) (u.s/xlen c) := by
  have e := approximate (j := u.S.q2) h.actA h.actB h.viewX h.sdef
  rw [h.xs.2.2] at e
  exact e

