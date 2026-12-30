module

public import PeakReview.Proofs.MeasuredWitness

/-! Using the measured average on the second coordinate of a panel. The average may be negative in the first panel. -/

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


variable {d C z : ℝ} {D : ZI}

theorem mean_cost (hp : View P R p) (hq : View Q S q) (hd : GapRange p q d)
    (he : measured I R S d) (hR : R ≤ 25899832)
    (hf : -786432 ≤ f) (hu : f ≤ P.x.hi+P.y.hi)
    (hc : C ≤ f/R + 1/8192) (hz : z ≤ 1+1/1024)
    (hl : z ≤ (D.lo-N₀:ℤ)/S+1/3000) (hm : f ≤ measureMean P Q I D) :
    Twin p q d (2*C-1) z := by
  have hr := hp.pos
  have h₁ : (f:ℝ) ≤ R :=
    (show (f:ℝ) ≤ size P by unfold size;exact_mod_cast hu).trans hp.total
  have h₂ : P.x.hi + P.y.hi ≤ 25899832 := by
    have := hp.total.trans hR;unfold size at this;exact_mod_cast this
  have h₃ : -50*N₀ < 2*f-1-(P.x.hi+P.y.hi) := by unfold tScale;omega
  refine twin_cuts hp hq hd he.2.2.hi
    (by linarith only [hc,(div_le_one hr).mpr h₁]) hz ?_ hl h₃ (measure_uses hp hq hm)
  have h₄ := hp.total
  unfold size at h₄
  have hh := (le_div_iff₀ hr).mp (show C - 1/8192 ≤ f/R from sub_le_iff_le_add.mpr hc)
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat]
  field_simp
  linarith only [hh,h₄,hp.large]

def secondBase (c : Cell 9) := (c 3).hi/zlen c-ratioZ c

theorem mean_cut {D : E7.Panel} (hd : D.w.d ≠ 2) :
    D.second ≤ measureMean D.L D.w.z D.det D.w.v.y := by
  rw [Panel.second,ite_eq_right hd]
  exact min_le_right ..

namespace Small
variable (h : Small i c t u)
include h

theorem secondBase_cap : secondBase c ≤ 1+1/1024 := by
  have hz := h.viewZ.pos
  unfold secondBase ratioZ
  field_simp;linarith only [h.VZmax.2,h.Zlen.1]

theorem secondBase_low : secondBase c ≤ (u.S.w.v.y.lo-N₀:ℤ)/zlen c+1/3000 := by
  have hz := h.viewZ.pos
  have hh : ((c 3).hi:ℝ) ≤ u.S.w.v.y.lo+50 := by exact_mod_cast h.loss_vy
  unfold secondBase ratioZ
  rw [Int.cast_sub,show (N₀:ℝ) = M₀ by norm_num [tScale]]
  field_simp;linarith only [hh,h.Zlen.1]

theorem meanL (hd : i.val/8 ≠ 2) :
    Twin (xdir c) (zdir c) (crossE i c) (2*(u.two.second/xlen c)-1) (secondBase c) := by
  have hd' : u.S.w.d ≠ 2 := by rw [h.mode];exact hd
  exact mean_cost h.viewX h.viewZ h.startE h.measuredE h.Xlen.2
    ((by decide : (-786432:ℤ) ≤ 0).trans h.L0) (second_simple u.two)
    (le_add_of_nonneg_right (by norm_num)) h.secondBase_cap h.secondBase_low (mean_cut (D := u.two) hd')

theorem meanS (hd : i.val/8 ≠ 2) :
    Twin (vdir c) (zdir c) (crossD i c) (2*firstS c u-1) (secondBase c) := by
  have hd' : u.S.w.d ≠ 2 := by rw [h.mode];exact hd
  have hl : -786432 ≤ u.S.one.second := by
    have := h.viewX.y.hi
    have hq : u.S.q.hi ≤ 786432 := h.qrange.2.2
    have := h.second;omega
  exact mean_cost h.viewV h.viewZ h.startD h.measuredD
    (h.Vlen.2.trans (by norm_num)) hl (second_simple u.S.one)
    h.approxS h.secondBase_cap h.secondBase_low (mean_cut (D := u.S.one) hd')

