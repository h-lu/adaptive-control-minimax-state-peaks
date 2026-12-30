module

public import PeakReview.Proofs.BothRows

/-! A common certificate for directed and measured quotients. The two sample indices are actual interval endpoints, and either denominator can be selected by the sign of the numerator. -/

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


variable {m y k' : ℤ} {C z d : ℝ}

def between (I : ZI) (m : ℤ) := I.lo ≤ m ∧ m ≤ I.hi
def supportsCut (I K : ZI) (y l k : ℤ) :=
  0 < K.lo → -50*N₀ < k → ∃ m n, between I m ∧ between K n ∧
    (k-1)*n+l*m ≤ y*N₀

theorem supportsCut.mono (h : supportsCut I K y l k)
    (hi : 0 ≤ I.lo) (hl : j ≤ l) (hk : k' ≤ k) : supportsCut I K y j k' := by
  intro hh h₀
  obtain ⟨m,n,hm,hn,he⟩ := h hh (h₀.trans_le hk)
  refine ⟨m,n,hm,hn,?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right hk 1) (hh.le.trans hn.1))
    (mul_le_mul_of_nonneg_right hl (hi.trans hm.1))).trans he

theorem round_witness (hm : between I m) (hv : f + l*m ≤ y*N₀)
    (hK : K.lo ≤ K.hi) (hk : k ≤ max (-50*N₀) (roundUp f (if 0 ≤ f then K.lo else K.hi))) :
    supportsCut I K y l k := by
  intro hh h₀
  let n := if 0 ≤ f then K.lo else K.hi
  have hn : between K n := by unfold n between;split <;> exact ⟨by omega,by omega⟩
  have hp := hh.trans_le hn.1
  have ht : k ≤ roundUp f n := (le_max_iff.mp hk).resolve_left h₀.not_ge
  refine ⟨m,n,hm,hn,?_⟩
  exact (add_le_add_left ((mul_le_mul_of_nonneg_right (sub_le_sub_right ht 1) hp.le).trans
    (outward f n hp).2.2.1.le) _).trans hv

theorem between.ratio (hm : between I m) (hp : Axis I R p) (hr : 0 < R) :
    0 ≤ (m:ℝ)/R ∧ (m:ℝ)/R ≤ p ∧ p ≤ m/R+1/10000 := by
  have h₁ := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ) |>.mpr hm.1) hr.le
  have h₂ := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ) |>.mpr hm.2) hr.le
  exact ⟨(hp.lo0 hr).trans h₁,h₂.trans hp.high,hp.low.trans (add_le_add_left h₁ _)⟩

theorem lift_factor (hm : between I m) (hp : Axis I R p) (hr : 0 < R) (hu : p ≤ 1)
    (hc : C ≤ 2) (hg : C ≤ z+1/3000) :
    p*C ≤ ((m:ℝ)/R)*z+1/1800 := by
  obtain ⟨hl,hh,hb⟩ := hm.ratio hp hr
  have h₁ := mul_le_mul_of_nonneg_left hg hl
  have h₂ := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hh)
  linarith only [h₁,h₂,hb,hh,hu]

set_option maxHeartbeats 500000 in
theorem cut_estimate (hp : Axis I R p) (hq : Axis K S q) (hp' : p ≤ 1) (hq' : q ≤ 1)
    (hR : 0 < R) (hS : 0 < S) (hs : p-q ≤ d) (hw : M₀/(R*S)*y ≤ d+1/4096)
    (hc : C ≤ 2) (hz : z ≤ 1+1/1024)
    (h₁ : C ≤ (k:ℝ)/R-1/R+1/3000) (h₂ : z ≤ l/S+1/3000)
    (hk : -50*N₀ < k) (ht : supportsCut I K y l k) :
    q*C + p*z ≤ d+2/1024 := by
  rcases eq_or_lt_of_le hq.lo with h|h
  · have h₃ := hq.low
    rw [← h,Int.cast_zero,zero_div] at h₃
    have h₄ := mul_le_mul_of_nonneg_left hc (hq.p0 hS)
    have h₅ := mul_le_mul_of_nonneg_left hz (hp.p0 hR)
    linarith only [h₃,h₄,h₅,hp',hs]
  obtain ⟨m,n,hm,hn,he⟩ := ht h hk
  have h₃ := lift_factor hm hp hR hp' (by linarith only [hz] : z ≤ 2) h₂
  have h₄ := lift_factor hn hq hS hq' hc h₁
  have h₅ : (n/S)*((k:ℝ)/R-1/R)+(m/R)*(l/S) ≤ M₀/(R*S)*y := by
    have hh : ((k:ℝ)-1)*n+l*(m:ℝ) ≤ (y:ℝ)*M₀ := by exact_mod_cast he
    field_simp;linarith only [hh]
  linarith only [h₃,h₄,h₅,hw]

