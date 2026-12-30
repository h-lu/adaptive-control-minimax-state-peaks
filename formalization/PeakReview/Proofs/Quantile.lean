module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Statement

/-! Quantile transport on a compact interval for strictly positive continuous densities. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

open MeasureTheory Set Real ProbabilityTheory
open scoped RealInnerProductSpace
namespace Gauss

variable {f g h : ℝ → ℝ} {a b t : ℝ}

theorem primitive_deriv (a : ℝ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun y => ∫ z in a..y, f z) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem inverse_deriv {F : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (f x) x) (hp : ∀ x, 0 < f x)
    (hc : Continuous F) (hm : StrictMono F) {c : ℝ} (x : ℝ) (hx : x*c ∈ Set.range F) :
    let Q := fun y => Function.invFun F (y*c)
    HasDerivAt Q (c / f (Q x)) x := by
  intro Q
  have he : F (Q x) = x*c := Function.invFun_eq hx
  have ht : Tendsto (fun y => y*c) (𝓝 x) (𝓝 (F (Q x))) := by rw [he];exact tendsto_id.mul_const _
  have hr : ∀ᶠ y in 𝓝 x, F (Q y) = y*c := by
    have h1 : F (Q x-1) < F (Q x) := hm (by linarith)
    have h2 : F (Q x) < F (Q x+1) := hm (by linarith)
    filter_upwards [(tendsto_order.mp ht).1 _ h1,(tendsto_order.mp ht).2 _ h2] with y hy hy'
    obtain ⟨z,_,hz⟩ := intermediate_value_Icc (show Q x-1 ≤ Q x+1 by linarith)
      hc.continuousOn (show y*c ∈ Icc _ _ from ⟨hy.le,hy'.le⟩)
    exact Function.invFun_eq ⟨z,hz⟩
  have hq : ContinuousAt Q x := by
    apply tendsto_order.mpr
    constructor
    · intro r hr'
      filter_upwards [hr,(tendsto_order.mp ht).1 _ (hm hr')] with y hy hyr
      exact hm.lt_iff_lt.mp (by rwa [hy])
    · intro r hr'
      filter_upwards [hr,(tendsto_order.mp ht).2 _ (hm hr')] with y hy hyr
      exact hm.lt_iff_lt.mp (by rwa [hy])
  have hd' : HasDerivAt (fun y => y*c) c x := by simpa using (hasDerivAt_id' x).mul_const c
  exact HasDerivAt.of_comp_left hq (hd _) hd' (hp _).ne' hr

theorem quantile (hf : Continuous f) (hp : ∀ x, 0 < f x) (hab : a < b) :
    let c := ∫ z in a..b, f z
    0 < c ∧ ∃ Q : ℝ → ℝ, Q 0 = a ∧ Q 1 = b ∧
      ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt Q (c / f (Q x)) x := by
  intro c
  let F := fun x => ∫ z in a..x, f z
  have hd : ∀ x, HasDerivAt F (f x) x := primitive_deriv _ hf
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hm : StrictMono F := strictMono_of_deriv_pos fun x => by rw [(hd x).deriv];exact hp x
  have h0 : F a = 0 := by simp [F]
  have h1 : F b = c := rfl
  have ht : 0 < c := h0 ▸ hm hab
  refine ⟨ht,fun y => Function.invFun F (y*c),?_,?_,?_⟩
  · dsimp only; rw [zero_mul,←h0,Function.leftInverse_invFun hm.injective a]
  · dsimp only; rw [one_mul,←h1,Function.leftInverse_invFun hm.injective b]
  intro x hx
  have hu : x*c ∈ Icc (F a) (F b) := by
    rw [h0,h1]
    exact ⟨mul_nonneg hx.1 ht.le,mul_le_of_le_one_left ht.le hx.2⟩
  obtain ⟨y,_,hy⟩ := intermediate_value_Icc hab.le hc.continuousOn hu
  exact inverse_deriv hd hp hc hm x ⟨y,hy⟩

