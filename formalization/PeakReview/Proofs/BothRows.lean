module

public import PeakReview.Proofs.DeterminantCut

/-! Using the simultaneous elimination on the final bounds for both differences. -/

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


open Mesh.Dual Mesh.Dual.Directions
variable {e : Dual.Point} {d : Case} {P₀ P₁ : Lin} {s₀ s₁ : Bool}

namespace Small
variable (h : Small i c t u)
include h

theorem both_estimate {j m f k : ℤ} {a b : ℝ} (hk : k ≤ u.both f j m)
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ u.x.x.hi+u.x.y.hi)
    (hj₀ : 0 ≤ j) (hj₁ : j ≤ u.S.q.hi) (hj : j/vlen c ≤ a+1/100000)
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ N₀) (hm : m/zlen c ≤ b+1/100000) :
    crossD i c * (k/xlen c) ≤ crossE i c * a + crossY i c * b + 1/1024 := by
  have hx := h.viewX.pos
  have hv := h.viewV.pos
  have hz := h.viewZ.pos
  have hu : (k:ℝ) ≤ xlen c :=
    (show (k:ℝ) ≤ size u.x by unfold size;exact_mod_cast hk₁).trans h.viewX.total
  have eh := h.measuredE
  have yh := h.measuredY
  have dh := h.measuredD
  have he := both_axis u hk hj₀ hm₀ dh.1 eh.2.1 yh.2.1
  have ej := (Int.cast_le (R := ℝ) |>.mpr hj₁).trans h.qhi
  have hj' : (j:ℝ) ≤ vlen c := by linarith only [ej,h.Vlen.1]
  have hm' : (m:ℝ) ≤ zlen c := (by exact_mod_cast hm₁ : (m:ℝ) ≤ M₀).trans h.Zlen.1
  refine combine_area dh.2.2.lo (lower_area_le hv hz h.vz dh h.startD.hi)
    (div_nonneg (nonneg hk₀) hx.le) ((div_le_one hx).mpr hu) h.Xlen.1
    (scaled_both hx hv hz he) ?_ ?_
  · exact area_product eh.2.2.hi h.startE.lo h.startE.hi
      (div_nonneg (nonneg hj₀) hv.le) ((div_le_one hv).mpr hj') hj
  exact area_product yh.2.2.hi h.startY.lo h.startY.hi
    (div_nonneg (nonneg hm₀) hz.le) ((div_le_one hz).mpr hm') hm

theorem bothF :
    crossD i c * (u.F₃/xlen c) ≤
      crossE i c * ((2*(u.h/vlen c)-u.S.r/vlen c)/2) +
      crossY i c * ((2*(u.S.w.m/zlen c)-u.S.w.g/zlen c)/2) + 1/1024 := by
  have hf : u.F₃ ≤ u.F₂ := min_le_left ..
  refine h.both_estimate (j := u.hr) (m := u.S.w.mr) (f := min u.F₁ u.two.star)
    hf h.F0 (h.F_U.trans (slab_simple ..)) h.hr_nonneg ?_ (half_width h.viewV.large _ _)
    h.mr_nonneg ?_ (half_width h.viewZ.large _ _)
  · exact (sub_le_self _ (Int.ediv_nonneg h.projV.1 (by decide))).trans h.h_upper
  exact (sub_le_self _ (Int.ediv_nonneg h.projZ.1 (by decide))).trans (min_le_left ..)

theorem bothG :
    crossD i c * (u.G₃/xlen c) ≤
      crossE i c * (u.j/vlen c) + crossY i c * (u.S.w.n₂/zlen c) + 1/1024 := by
  have hg : u.G₃ ≤ u.G₂ := min_le_left ..
  exact h.both_estimate (j := u.j) (m := u.S.w.n₂) (f := min u.G₁ u.two.second)
    hg h.failed.2.1 ((G_L _).trans (second_simple ..)) h.j0 h.j_upper
    (le_add_of_nonneg_right (by norm_num)) h.n0 (min_le_left ..) (le_add_of_nonneg_right (by norm_num))

open Quad
local infixl:71 " ⋄ " => Quad.prod

theorem both_rows :
    let d := scenario i c
    Satisfies (point i c u)
      [pad 2 (d.E ⋄ hr₂+d.Y ⋄ mr₂-d.D ⋄ (2 • F)),pad 1 (d.E ⋄ J+d.Y ⋄ n₂-d.D ⋄ G)] := by
  simp only [okCons,okNil,and_true,pad,q_smul,q_sub,Quad.val,l_sub,l_smul,
    eval_D,eval_E,eval_Y,mr₂,hr₂,Directions.H,r,m,g,n₂,F,G,J,o,Lin.val,
    Nat.reduceMod,point,Nat.cast_one,Nat.cast_ofNat]
  constructor
  · linarith only [h.bothF]
  linarith only [h.bothG]

