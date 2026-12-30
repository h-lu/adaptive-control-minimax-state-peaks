module

public import PeakReview.Proofs.MiddleBounds

/-! A common denominator for the two normalized coordinates of each ray. The numerator is the original upper endpoint even when the contracted coordinate has a smaller upper endpoint. -/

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


variable {R S p a : ℝ}

def size (P : Ray) : ℝ := P.x.hi + (P.y.hi : ℝ)
def dir (P : Ray) : ℝ := P.x.hi / size P

theorem other_dir (h : 0 < size P) : 1 - dir P = P.y.hi / size P := by
  rw [dir,← div_self h.ne',← sub_div,size]
  congr 1
  ring

structure Axis (I : ZI) (R p : ℝ) : Prop where
  lo : 0 ≤ I.lo
  le : I.lo ≤ I.hi
  high : (I.hi : ℝ)/R ≤ p
  low : p ≤ (I.lo : ℝ)/R + 1/10000

structure View (P : Ray) (R p : ℝ) : Prop where
  large : 524288 ≤ R
  x : Axis P.x R p
  y : Axis P.y R (1-p)

structure Action (I : ZI) (a : ℝ) : Prop where
  lo : 0 ≤ I.lo
  le : I.lo ≤ I.hi
  cap : I.hi ≤ N₀
  width : I.hi-I.lo ≤ 41
  val : (I.hi:ℝ) = M₀*a

theorem Axis.hi (h : Axis I R p) : 0 ≤ I.hi := h.lo.trans h.le

theorem Axis.hi0 (h : Axis I R p) (hR : 0 < R) : 0 ≤ (I.hi:ℝ)/R :=
  div_nonneg (nonneg h.hi) hR.le

theorem Axis.lo0 (h : Axis I R p) (hR : 0 < R) : 0 ≤ (I.lo:ℝ)/R :=
  div_nonneg (nonneg h.lo) hR.le

theorem Axis.p0 (h : Axis I R p) (hR : 0 < R) : 0 ≤ p := (h.hi0 hR).trans h.high

theorem Axis.le' (h : Axis I R p) (hR : 0 < R) : (I.lo:ℝ)/R ≤ (I.hi:ℝ)/R :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h.le) hR.le

theorem Axis.upper (h : Axis I R p) (hR : 0 < R) : (I.lo:ℝ)/R ≤ p :=
  (h.le' hR).trans h.high

theorem Axis.lift (h : Axis I R p) (hR : 0 < R) : (I.hi:ℝ) ≤ R*p := by
  rw [mul_comm];exact (div_le_iff₀ hR).mp h.high

theorem View.pos (h : View P R p) : 0 < R := lt_of_lt_of_le (by norm_num) h.large
theorem View.p0 (h : View P R p) : 0 ≤ p := h.x.p0 h.pos
theorem View.p1 (h : View P R p) : p ≤ 1 := sub_nonneg.mp (h.y.p0 h.pos)
theorem View.total (h : View P R p) : size P ≤ R := by
  unfold size
  linarith only [h.x.lift h.pos,h.y.lift h.pos]

theorem Action.a0 (h : Action I a) : 0 ≤ a := by
  linarith only [nonneg (h.lo.trans h.le),h.val]
theorem Action.a1 (h : Action I a) : a ≤ 1 := by
  have hu : (I.hi:ℝ) ≤ M₀ := by exact_mod_cast h.cap
  linarith only [hu,h.val]

theorem Action.tight (h : Action I a) : a ≤ (I.lo:ℝ)/M₀ + 1/20000 := by
  have hw : (I.hi:ℝ)-I.lo ≤ 41 := by exact_mod_cast h.width
  linarith only [h.val,hw]

theorem Action.weaker (h : Action I a) : (I.lo:ℝ)/M₀ ≤ a := by
  have hc := Int.cast_le (R := ℝ) |>.mpr h.le
  linarith only [hc,h.val]

theorem axis_of_sub (h₀ : 0 ≤ K.lo) (hs : sub K I) (ho : ordered I)
    (hR : 0 < R) (hw : 10000*((K.hi:ℝ)-K.lo) ≤ R) :
    Axis I R (K.hi/R) := by
  refine ⟨h₀.trans hs.1,of_decide_eq_true ho,
    div_le_div_of_nonneg_right (Int.cast_le.mpr hs.2) hR.le,?_⟩
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ hR]
  linarith only [hw,Int.cast_le (R := ℝ) |>.mpr hs.1]

theorem view_of_sub (h₁ : 0 ≤ P.x.lo) (h₂ : 0 ≤ P.y.lo)
    (hs : raySub P P') (ho : rayOK P')
    {k : ℤ} (hw : length P.x ≤ k) (hw' : length P.y ≤ k)
    (hR : 524288 ≤ size P) (hc : 10000*(k:ℝ) ≤ size P) :
    View P' (size P) (dir P) := by
  have hp : 0 < size P := lt_of_lt_of_le (by norm_num) hR
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ho
  refine ⟨hR,axis_of_sub h₁ hs.1 hx hp ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hw : (P.x.hi:ℝ)-P.x.lo ≤ k)
      (by norm_num : (0:ℝ) ≤ 10000)).trans hc
  rw [other_dir hp]
  exact axis_of_sub h₂ hs.2.1 hy hp
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast hw' : (P.y.hi:ℝ)-P.y.lo ≤ k)
      (by norm_num : (0:ℝ) ≤ 10000)).trans hc)

