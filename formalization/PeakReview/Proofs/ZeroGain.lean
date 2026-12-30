module

public import PeakReview.Proofs.ZeroEndpoint

/-! The zero-gain bound when the preceding ambiguous coordinate has magnitude at most one. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

namespace Pair

variable {d : Pair} {first : Bool}

theorem Hot.zero (H : d.Hot) (hz : |d.Z| ≤ 1) : d.g-d.c*d.s ≤ 2 := by
  have h₀ : d.τ*d.Bx*d.Z ≤ d.τ*d.U := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_pos H.excess]
    exact (mul_le_of_le_one_right (mul_nonneg H.excess.le (abs_nonneg _)) hz).trans
      (mul_le_mul_of_nonneg_left H.B_bound H.excess.le)
  have h₁ : (d.P₀*d.m-d.Q₀*d.f)*d.r ≤ |d.P₀*d.m-d.Q₀*d.f| *|d.r| :=
    (le_abs_self _).trans (abs_mul ..).le
  have hw : d.b*d.P₀*d.w ≤ d.b*|d.P₀| *(1-|d.r|) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg H.b]
    exact mul_le_mul_of_nonneg_left H.w (mul_nonneg H.b (abs_nonneg _))
  have hy := mul_le_mul_of_nonneg_left (abs_le.mp H.y).1 (mul_nonneg H.b H.Qlo)
  rw [d.expand_g H.bp.ne']
  linarith [mul_le_mul_of_nonneg_right H.zero₀ (sub_nonneg.mpr H.toGood.r₁),
    mul_le_mul_of_nonneg_right H.zero₁ (abs_nonneg d.r)]

theorem Good.trace_le (H : d.Good) : d.g ≤ 2+(d.h+d.f)*d.s := by
  linarith [d.bare,(abs_le.mp H.det₂).1]

theorem Good.zero_signed (H : d.Good) (hz : |d.Z| ≤ 1) (hs : 0 ≤ d.s) :
    d.g ≤ 2+d.c*|d.s| := by
  rw [abs_of_nonneg hs]
  rcases le_or_gt (d.h+d.f) d.c with h|h
  · exact H.trace_le.trans (by linarith [mul_le_mul_of_nonneg_right h hs])
  have ht : d.Hot := ⟨H,sub_pos.mpr h⟩
  linarith [ht.zero hz]

theorem Good.zero_upper (H : d.Good) (hz : |d.Z| ≤ 1) : d.g ≤ 2+d.c*|d.s| := by
  rcases le_total 0 d.s with hs|hs
  · exact H.zero_signed hz hs
  have hh := H.flip.zero_signed hz (by rw [flip_s,neg_nonneg];exact hs)
  rw [flip_g,flip_s,abs_neg] at hh
  exact hh

theorem Good.zero (H : d.Good) (hz : |d.Z| ≤ 1) : |d.g| ≤ 2+d.c*|d.s| := by
  have hh := H.rev.zero_upper (by change |-d.Z| ≤ 1;rwa [abs_neg])
  rw [rev_g,rev_s,abs_neg] at hh
  exact abs_le.mpr ⟨neg_le.mp hh,H.zero_upper hz⟩

theorem zero_gain (h : B.data) (hz : |B.z B.i| ≤ 1) : B.aim 0 := by
  have hh := (ordered_good h).zero hz
  rw [ordered_g,ordered_s] at hh
  rw [Probe.aim,zero_mul,sub_zero]
  exact hh

