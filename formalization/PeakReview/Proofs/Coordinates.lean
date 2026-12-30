module

public import Statement

/-! Orthogonal decomposition of standard Gaussian laws via characteristic functions. -/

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

open Module

instance normalLaw_prob (k : ℕ) : IsProbabilityMeasure (normalLaw k) := by
  unfold normalLaw;infer_instance

section

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace G] [BorelSpace G]

theorem split_law (J : E × F →ₗ[ℝ] G)
    (hd : finrank ℝ E + finrank ℝ F = finrank ℝ G)
    (hp : ∀ z, ‖J z‖^2 = ‖z.1‖^2 + ‖z.2‖^2) :
    ((stdGaussian E).prod (stdGaussian F)).map J = stdGaussian G := by
  have hi : Function.Injective J := by
    intro x y he
    have hs := hp (x-y)
    rw [map_sub,he,sub_self,norm_zero] at hs
    simp only [Prod.fst_sub,Prod.snd_sub] at hs
    exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x.2-y.2‖])))
      (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x.1-y.1‖])))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_prod.trans hd)).mp hi
  have he (x y : E × F) : ⟪J x, J y⟫ = ⟪x.1,y.1⟫ + ⟪x.2,y.2⟫ := by
    have h := hp (x+y)
    rw [map_add,norm_add_sq_real,hp,hp,Prod.fst_add,Prod.snd_add,norm_add_sq_real,
      norm_add_sq_real] at h
    linarith
  apply Measure.ext_of_charFun
  funext t
  obtain ⟨y,rfl⟩ := hs t
  rw [charFun_apply,integral_map J.continuous_of_finiteDimensional.aemeasurable (by fun_prop)]
  simp_rw [he, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun x : E => Complex.exp (⟪x,y.1⟫ * Complex.I))
    (fun z : F => Complex.exp (⟪z,y.2⟫ * Complex.I)),←charFun_apply,←charFun_apply,charFun_stdGaussian,charFun_stdGaussian,
    charFun_stdGaussian,←Complex.exp_add,←Complex.ofReal_pow ‖J y‖,hp]
  push_cast
  congr 1
  ring

theorem map_standard (P : E →ₗ[ℝ] F)
    (hp : ∀ t : F, ∃ u : E, ‖u‖ = ‖t‖ ∧ ∀ x, ⟪P x,t⟫ = ⟪x,u⟫) :
    (stdGaussian E).map P = stdGaussian F := by
  apply Measure.ext_of_charFun
  funext t
  obtain ⟨u,hu,he⟩ := hp t
  rw [charFun_apply,integral_map P.continuous_of_finiteDimensional.aemeasurable (by fun_prop)]
  simp_rw [he]
  rw [←charFun_apply,charFun_stdGaussian,charFun_stdGaussian,hu]

end

theorem normal_real : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian,charFun_gaussianReal,←Complex.ofReal_pow,Real.norm_eq_abs,sq_abs]
  simp [neg_div]

def cons (k : ℕ) : ℝ × Euclid k →ₗ[ℝ] Euclid (k+1) where
  toFun p := WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
  map_add' x y := by ext i; cases i using Fin.cases <;> simp
  map_smul' r x := by ext i; cases i using Fin.cases <;> simp

theorem cons_law (k : ℕ) :
    ((gaussianReal 0 1).prod (normalLaw k)).map (cons k) = normalLaw (k+1) := by
  rw [←normal_real]
  apply split_law
  · simp [Euclid, Nat.add_comm]
  intro z
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Real.norm_eq_abs,sq_abs,
    Fin.sum_univ_succ]
  simp [cons]

