module

public import PeakReview.Proofs.Perturb

/-! A strict violation persists at interior widths of distinct sizes and nonzero projection. -/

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

variable {a b : ℝ}

theorem exists_tilt (d : Pair) (hz : 1 ≤ d.Z) (ht : |d.t| ≤ d.Z) :
    ∃ a b : ℝ, (0 < a ∧ a < 1) ∧ (0 < b ∧ b < 1) ∧ a ≠ b ∧
      a*d.Z+b*d.t ≠ 0 ∧ |a*d.Z+b*d.t| < 1 ∧ |a*d.X+b*d.Y| < 1/2 := by
  have hr : ∀ᶠ v : ℝ in 𝓝 0, |2*v*d.Z+v*d.t| < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num)
  have hs : ∀ᶠ v : ℝ in 𝓝 0, |2*v*d.X+v*d.Y| < 1/2 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num)
  have hu : ∀ᶠ v : ℝ in 𝓝 0, v < 1/2 := gt_mem_nhds (by norm_num)
  obtain ⟨v,hv,hv',h₁,h₂⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v)
    ((hu.and
      (hr.and hs)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨2*v,v,⟨by linarith,by linarith⟩,⟨hv,by linarith⟩,by linarith,by
    nlinarith [(abs_le.mp ht).1],h₁,h₂⟩

theorem avoid_zero (a : ℝ) (hb : b ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, mix a b ε ≠ 0 := by
  by_cases ha : a = 0
  · filter_upwards [self_mem_nhdsWithin] with ε he
    rw [ha,mix,mul_zero,zero_add]
    exact mul_ne_zero (ne_of_gt he) hb
  have hh : ContinuousAt (mix a b) 0 := by unfold mix;fun_prop
  exact (hh.eventually_ne (by simpa [mix] using ha)).filter_mono nhdsWithin_le_nhds

theorem bad_open (d : Pair) (first : Bool) (a b : ℝ)
    (h : ¬d.goal first (clip (d.X/d.Z))) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let t := d.perturb a b ε
      ¬t.goal first (clip (t.X/t.Z)) := by
  let F := fun ε => let t := d.perturb a b ε; 2+t.cost first*|t.s|
  let G := fun ε => let t := d.perturb a b ε; |t.g-clip (t.X/t.Z)*t.s|
  have hf : ContinuousAt F 0 := by
    cases first <;> simp only [F,cost,c,s,X,Y,perturb,mix,Bool.false_eq_true,ite_false,ite_true] <;>
      fun_prop
  have hg : ContinuousAt G 0 := by
    simp only [G,g,s,X,Y,clip,perturb,mix,div_eq_mul_inv]
    fun_prop
  have he : d.perturb a b 0 = d := by simp [perturb,mix]
  have hh : F 0 < G 0 := by simp only [F,G,he];exact lt_of_not_ge h
  filter_upwards [(hf.eventually_lt hg hh).filter_mono nhdsWithin_le_nhds] with ε hε
  exact hε.not_ge

structure Generic (d : Pair) (first : Bool) : Prop where
  legal : d.Legal first
  Z : 1 ≤ d.Z
  t : |d.t| ≤ d.Z
  a : 0 < d.a ∧ d.a < 1
  b : 0 < d.b ∧ d.b < 1
  u : 0 < |d.r| ∧ |d.r| < 1
  distinct : d.a ≠ d.b
  s : |d.s| ≤ 1/2
  fail : ¬d.goal first (clip (d.X/d.Z))

