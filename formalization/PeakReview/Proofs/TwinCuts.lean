module

public import PeakReview.Proofs.PairWitness

/-! Both selected coordinates place the required bounds on a signed sum. The two estimates can then be added. -/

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


variable {C z d : ℝ} {y : ℤ}

structure Twin (p q d C z : ℝ) : Prop where
  left : q*C+p*z ≤ d+2/1024
  right : (1-q)*C+(1-p)*z ≤ d+2/1024

theorem twin_cuts (hp : View P R p) (hq : View Q S q)
    (hd : GapRange p q d) (hw : M₀/(R*S)*y ≤ d+1/4096)
    (hc : C ≤ 2) (hz : z ≤ 1+1/1024)
    (h₁ : C ≤ (k:ℝ)/R+1/4000) (h₂ : z ≤ l/S+1/3000)
    (hk : -50*N₀ < k)
    (ht : ∀ i, supportsCut (coord i P) (coord i Q) y l k) :
    Twin p q d C z := by
  have h₃ : C ≤ (k:ℝ)/R - 1/R + 1/3000 := by linarith only [h₁,oneOver hp.large]
  exact ⟨cut_estimate hp.x hq.x hp.p1 hq.p1 hp.pos hq.pos hd.left hw hc hz h₃ h₂ hk (ht true),
    cut_estimate hp.y hq.y (by linarith only [hp.p0]) (by linarith only [hq.p0])
      hp.pos hq.pos (by linarith only [hd.right]) hw hc hz h₃ h₂ hk (ht false)⟩

def fDir (c : Cell 9) (u : E7.Last) := (c 4).hi/vlen c - ratioV c u + u.S.r/vlen c
def gDir (c : Cell 9) (u : E7.Last) := (c 5).hi/vlen c - ratioV c u

namespace Small
variable (h : Small i c t u)
include h

theorem fDir_shift : fDir c u ≤ shiftF u/vlen c + 1/3000 := by
  have he : (c 4).hi-u.S.q.lo+u.S.r ≤ shiftF u+70 := by
    unfold shiftF;have := h.loss_xx;have := h.qgap;omega
  have hr : ((c 4).hi:ℝ)-u.S.q.lo+u.S.r ≤ shiftF u+70 := by exact_mod_cast he
  have hv := h.viewV.pos
  unfold fDir ratioV;field_simp;linarith only [hr,h.Vlen.1]
theorem gDir_shift : gDir c u ≤ shiftG u/vlen c + 1/3000 := by
  have he : (c 5).hi-u.S.q.lo ≤ shiftG u+70 := by
    unfold shiftG;have := h.loss_xy;have := h.qgap;omega
  have hr : ((c 5).hi:ℝ)-u.S.q.lo ≤ shiftG u+70 := by exact_mod_cast he
  have hv := h.viewV.pos
  unfold gDir ratioV;field_simp;linarith only [hr,h.Vlen.1]

theorem first_limit : (u.S.one.first:ℝ) ≤ vlen c :=
  (show (u.S.one.first:ℝ) ≤ size u.S.w.v by
    unfold size;exact_mod_cast (show u.S.one.first ≤ u.S.w.v.x.hi+u.S.w.v.y.hi
      from first_simple u.S.one)).trans h.viewV.total
theorem second_limit : (u.S.one.second:ℝ) ≤ vlen c :=
  (show (u.S.one.second:ℝ) ≤ size u.S.w.v by
    unfold size;exact_mod_cast (show u.S.one.second ≤ u.S.w.v.x.hi+u.S.w.v.y.hi
      from second_simple u.S.one)).trans h.viewV.total

theorem fDir_limit : fDir c u ≤ 1+1/1024 := by
  have hh : (u.S.r:ℝ)/vlen c ≤ u.h/vlen c :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr h.hr) h.viewV.pos.le
  have hp := div_nonneg (nonneg h.projV.1) h.viewV.pos.le
  have hc := h.approxR
  unfold fDir;unfold firstR at hc
  linarith only [hc,hh,hp,(div_le_one h.viewV.pos).mpr h.first_limit]
theorem gDir_limit : gDir c u ≤ 1+1/1024 := by
  have hp := div_nonneg (nonneg h.j0) h.viewV.pos.le
  have hc := h.approxS
  unfold gDir;unfold firstS at hc
  linarith only [hc,hp,(div_le_one h.viewV.pos).mpr h.second_limit]

theorem baseF_good : -50*N₀ < baseF u := by
  have hs : u.two.rawF ≤ u.x.x.hi+u.x.y.hi := slab_simple ..
  have h₁ : u.x.x.hi ≤ (c 4).hi := h.xs.1.2
  have h₂ : u.x.y.hi ≤ (c 5).hi := h.xs.2.1.2
  have := h.totals.2.2.2.2.2; have := h.F0
  unfold baseF tScale;omega

theorem baseG_good : -50*N₀ < baseG u := by
  have hs : u.two.second ≤ u.x.x.hi+u.x.y.hi := second_simple _
  have h₁ : u.x.x.hi ≤ (c 4).hi := h.xs.1.2
  have h₂ : u.x.y.hi ≤ (c 5).hi := h.xs.2.1.2
  have := h.totals.2.2.2.2.2; have := h.failed.2.1
  unfold baseG tScale;omega

