module

public import PeakReview.Proofs.ToSection

/-! The free coefficient contributes its full absolute prediction value at a zero regressor coordinate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

namespace Zero

variable {v : Chart} {r x y : ℝ}

open Slice

def single (v : Chart) (r : ℝ) := image v r 1 1 v.p
def endValue (v : Chart) (r : ℝ) := v.X*cap 1 v.p r + |v.Y|

theorem opposite {A B C : ℝ} (ha : t ∈ image v r A B C) :
    -t ∈ image v (-r) A B C := by
  obtain ⟨x,y,⟨hx,hy,hz⟩,ht⟩ := ha
  refine ⟨-x,-y,⟨by simpa,by simpa,?_⟩,by linarith⟩
  rwa [mul_neg,←neg_add,neg_sub_neg,abs_sub_comm]

theorem end_le (h : v.Bounds) (hk : v.k = 0) (ha : t ∈ single v r) :
    t ≤ endValue v r := by
  obtain ⟨x,y,⟨hx,hy,hz⟩,rfl⟩ := ha
  rw [hk,zero_mul,add_zero] at hz
  have he : x ≤ cap 1 v.p r := le_min ((le_abs_self _).trans hx) (by linarith [(abs_le.mp hz).1])
  exact add_le_add (mul_le_mul_of_nonneg_left he (div_nonneg h.x h.p.le))
    ((le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) hy))

theorem attain (h : v.Bounds) (hk : v.k = 0) (hr : |r| ≤ 1+v.p) :
    endValue v r ∈ single v r := by
  rw [abs_le] at hr
  refine ⟨cap 1 v.p r,outwardUnit v.Y,⟨?_,(outward_abs _).le,?_⟩,?_⟩
  · exact abs_le.mpr ⟨le_min (by norm_num) (by linarith),min_le_left ..⟩
  · rw [hk,zero_mul,add_zero,cap,min_def,abs_le]
    split <;> constructor <;> linarith [h.p]
  rw [endValue,mul_comm v.Y,outward_mul]

theorem endpoints (h : v.Bounds) (hk : v.k = 0) (hr : |r| ≤ 1+v.p) :
    sSup (single v r) = endValue v r ∧ sInf (single v r) = -endValue v (-r) := by
  have hr' : |-r| ≤ 1+v.p := by rwa [abs_neg]
  exact ⟨IsGreatest.csSup_eq ⟨attain h hk hr,fun _ ht => end_le h hk ht⟩,
    IsLeast.csInf_eq ⟨by simpa only [single,neg_neg] using opposite (attain h hk hr'),
      fun _ ht => neg_le.mp (end_le h hk (opposite ht))⟩⟩

def width (v : Chart) (r : ℝ) :=
  v.x*min 1 ((1+v.p-|r|)/(2*v.p)) + |v.Y|

theorem radius (h : v.Bounds) (hk : v.k = 0) (hr : |r| ≤ 1+v.p) :
    rad (single v r) = width v r := by
  obtain ⟨hu,hl⟩ := endpoints h hk hr
  have hp := h.p
  rw [rad,hu,hl,endValue,endValue,sub_neg_eq_add,add_add_add_comm,←mul_add,cap_sum,
    span,min_eq_right (show 2*v.p ≤ 2*1 by linarith [h.p₁]),width,Chart.X]
  have he (x : ℝ) : min 1 (x/(2*v.p)) = min (2*v.p) x / (2*v.p) := by
    rw [←min_div_div_right (by positivity),div_self (by positivity)]
  rw [he]
  field_simp
  ring


theorem diff_zero (hk : v.k = 0) : v.diff = |v.a| := by simp [Chart.diff,Chart.u,hk]

def shrink (v : Chart) := |v.a| * v.X+v.b*|v.Y|

theorem reduced (h : v.Bounds) (hk : v.k = 0)
    (hf : t ∈ image v r (1-|v.a|) (1-v.b) (v.p-v.diff)) :
    t+shrink v ≤ endValue v r := by
  obtain ⟨x,y,⟨hx,hy,hz⟩,rfl⟩ := hf
  rw [hk,zero_mul,add_zero,diff_zero hk] at hz
  have ht : x+|v.a| ≤ cap 1 v.p r :=
    le_min (by linarith [(abs_le.mp hx).2]) (by linarith [(abs_le.mp hz).1])
  have hu : v.Y*y ≤ |v.Y| * (1-v.b) := (le_abs_self (v.Y*y)).trans (by
    rw [abs_mul];exact mul_le_mul_of_nonneg_left hy (abs_nonneg v.Y))
  have hn : 0 ≤ v.X := div_nonneg h.x h.p.le
  unfold shrink endValue
  linarith only [hu,mul_le_mul_of_nonneg_left ht hn]

theorem distance_bound (h : v.Bounds) (hk : v.k = 0) (hr : |r| ≤ 1+v.p)
    (hf : t ∈ image v r (1-|v.a|) (1-v.b) (v.p-v.diff)) :
    shrink v ≤ rad (single v r) - |t-mid (single v r)| := by
  obtain ⟨hs,hi⟩ := endpoints h hk hr
  rw [le_sub_comm,abs_le,rad,mid,hi,hs]
  constructor <;> linarith only [reduced h hk hf,reduced h hk (opposite hf)]

