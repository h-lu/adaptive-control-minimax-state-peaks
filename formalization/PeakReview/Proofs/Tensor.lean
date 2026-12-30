module

public import PeakReview.Proofs.Coordinates
public import PeakReview.Proofs.Line

/-! The Gaussian Prékopa–Leindler inequality for bounded positive continuous functions. -/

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

structure Test {E : Type} [TopologicalSpace E] (f : E → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x, 0 < f x
  le : ∀ x, f x ≤ 1

namespace Test

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {f : E → ℝ}

theorem comp (hf : Test f) {g : F → E} (hg : Continuous g) : Test (fun x => f (g x)) :=
  ⟨hf.cont.comp hg,fun _ => hf.pos _,fun _ => hf.le _⟩

theorem norm_le (hf : Test f) (x : E) : ‖f x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_pos (hf.pos _)]
  exact hf.le _

variable [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]

theorem int (hf : Test f) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hf.cont.aestronglyMeasurable (ae_of_all _ hf.norm_le)

theorem int_pos (hf : Test f) : 0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hf.pos x).le) (hf.int μ)]
  have he : Function.support f = univ := by ext x; simp [(hf.pos x).ne']
  rw [he,measure_univ];exact zero_lt_one

theorem int_le (hf : Test f) : (∫ x, f x ∂μ) ≤ 1 := by
  simpa using integral_mono (hf.int μ) (integrable_const 1) hf.le

theorem integrate [FirstCountableTopology F] {g : F → E → ℝ} (hg : Test (Function.uncurry g)) :
    Test (fun y => ∫ x, g y x ∂μ) := by
  have ht (y) : Test (g y) := hg.comp (g := fun x => (y,x)) (by fun_prop)
  refine ⟨?_,fun y => (ht y).int_pos _,fun y => (ht y).int_le _⟩
  exact continuous_of_dominated (fun y => ((ht y).int _).1)
    (fun y => ae_of_all _ (ht y).norm_le) (integrable_const _)
    (ae_of_all _ (fun x => (hg.comp (g := fun y => (y,x)) (by fun_prop)).cont))

end Test

variable {s t : ℝ}

abbrev phi := gaussianPDFReal 0 1

theorem phi_pos (x : ℝ) : 0 < phi x := gaussianPDFReal_pos _ _ _ one_ne_zero

theorem phi_cont : Continuous phi := by
  simp only [phi,gaussianPDFReal_def]
  fun_prop

theorem phi_logconcave (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1) (x y : ℝ) :
    (phi x)^s * (phi y)^t ≤ phi (s*x+t*y) := by
  let a := (√(2*π))⁻¹
  have ha : 0 < a := by unfold a;positivity
  have hphi (x : ℝ) : phi x = a * exp (-x^2 / 2) := by simp [phi,gaussianPDFReal,a]
  rw [hphi,hphi,hphi,mul_rpow ha.le (exp_pos _).le,mul_rpow ha.le (exp_pos _).le,
    mul_mul_mul_comm,←rpow_add ha,he,rpow_one,←exp_mul,←exp_mul,←exp_add]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [exp_le_exp]
  have eq : s*x^2+t*y^2 - (s*x+t*y)^2 = s*t*(x-y)^2 := by
    rw [show s = 1-t by linarith];ring
  linarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x-y))]

theorem with_phi {f : ℝ → ℝ} (hf : Test f) : Integrable (fun x => phi x * f x) := by
  apply (integrable_gaussianPDFReal 0 1).mono' (phi_cont.mul hf.cont).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_pos (mul_pos (phi_pos _) (hf.pos _))]
  exact mul_le_of_le_one_right (phi_pos _).le (hf.le _)

theorem line_gaussian {f g h : ℝ → ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1)
    (hf : Test f) (hg : Test g) (hh : Test h) (hc : ∀ x y, f x^s * g y^t ≤ h (s*x+t*y)) :
    (∫ x, f x ∂gaussianReal 0 1)^s * (∫ x, g x ∂gaussianReal 0 1)^t ≤
    ∫ x, h x ∂gaussianReal 0 1 := by
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero,smul_eq_mul]
  apply transport_line hs ht he (phi_cont.mul hf.cont) (phi_cont.mul hg.cont)
    (phi_cont.mul hh.cont) (fun _ => mul_pos (phi_pos _) (hf.pos _))
    (fun _ => mul_pos (phi_pos _) (hg.pos _)) (with_phi hf) (with_phi hg) (with_phi hh)
  intro x y
  simp only [Pi.mul_apply]
  rw [mul_rpow (phi_pos x).le (hf.pos _).le,mul_rpow (phi_pos y).le (hg.pos _).le,
    mul_mul_mul_comm]
  exact mul_le_mul (phi_logconcave hs ht he x y) (hc x y)
    (by have := hf.pos x;have := hg.pos y;positivity) (phi_pos _).le


def along {k : ℕ} (f : Euclid (k+1) → ℝ) (x : ℝ) (z : Euclid k) := f (cons k (x,z))

theorem along_test {k : ℕ} {f : Euclid (k+1) → ℝ} (hf : Test f) :
    Test (Function.uncurry (along f)) := hf.comp (cons k).continuous_of_finiteDimensional

theorem along_eq {k : ℕ} {f : Euclid (k+1) → ℝ} (hf : Test f) :
    (∫ z, f z ∂normalLaw (k+1)) =
      ∫ x, ∫ z, along f x z ∂normalLaw k ∂gaussianReal 0 1 := by
  rw [← cons_law,integral_map (cons k).continuous_of_finiteDimensional.aemeasurable
    hf.cont.aestronglyMeasurable]
  exact integral_prod _ ((along_test hf).int _)

theorem tensor (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1)
    {k : ℕ} {f g h : Euclid k → ℝ} (hf : Test f) (hg : Test g) (hh : Test h)
    (hc : ∀ x y, f x^s * g y^t ≤ h (s • x + t • y)) :
    (∫ z, f z ∂normalLaw k)^s * (∫ z, g z ∂normalLaw k)^t ≤
      ∫ z, h z ∂normalLaw k := by
  induction k with
  | zero =>
    have h0 (u : Euclid 0 → ℝ) : (∫ z, u z ∂normalLaw 0) = u 0 := by
      calc
        _ = ∫ _z, u 0 ∂normalLaw 0 :=
          integral_congr_ae (ae_of_all _ (fun z => congrArg u (Subsingleton.elim z _)))
        _ = _ := by simp
    rw [h0,h0,h0]
    simpa using hc 0 0
  | succ k ih =>
    rw [along_eq hf,along_eq hg,along_eq hh]
    apply line_gaussian hs ht he (Test.integrate _ (along_test hf))
      (Test.integrate _ (along_test hg)) (Test.integrate _ (along_test hh))
    intro x y
    have hfix {u : Euclid (k+1) → ℝ} (hu : Test u) (r : ℝ) : Test (along u r) :=
      (along_test hu).comp (g := fun z => (r,z)) (by fun_prop)
    apply ih (hfix hf _) (hfix hg _) (hfix hh _)
    intro z w
    have e : (s*x+t*y,s • z + t • w) = s • (x,z) + t • (y,w) := rfl
    unfold along
    rw [e,map_add,map_smul,map_smul]
    exact hc _ _

