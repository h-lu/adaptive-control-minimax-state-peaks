module

public import PeakReview.Proofs.PlaneTools

/-! The planar family of two possible rows after a single nonzero regressor. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

theorem updated_pair {m : Point} :
    m+d ∈ update (prior 2 D) x y i ∧ m-d ∈ update (prior 2 D) x y i ↔
    (∀ j, |m j|+|d j| ≤ D) ∧ |y i - m ⬝ᵥ x|+|d ⬝ᵥ x| ≤ 1 := by
  simpa [update,posterior] using pair_iff D [⟨x,y⟩] i m d

def diff (D a : ℝ) (i : Fin 2) (e : Point) :=
  pt i (D*a*e i) (-D*e (other i))

def obs (D s t a σ : ℝ) (i : Fin 2) (e : Point) : Point :=
  fun j => σ*e j*(if i=j then radius D s t-2*D*a*s else -radius D s t)

def focus (D a σ : ℝ) (i : Fin 2) (e : Point) :=
  pt i (σ*e i*(D*(1-a))*e i) 0

variable {e : Point} {σ : ℝ}

theorem coord_square {a : ℝ} (h : |a| = 1) : a*a=1 := by rw [←sq,←sq_abs,h,one_pow]

theorem full (D : ℝ) (e : Point) (hD : 0 ≤ D) (he : ∀ i, |e i|=1) :
    D • e ∈ box 2 D := by
  intro i
  simp [abs_mul,he,abs_of_nonneg hD]

theorem sign_eval (i : Fin 2) (e x : Point) (h₁ : e i*x i = s)
    (h₂ : e (other i)*x (other i) = t) : e ⬝ᵥ x = s+t := by rw [dot i,h₁,h₂]

theorem diff_self (D a : ℝ) (i : Fin 2) (e x : Point) (h₁ : e i*x i = s)
    (h₂ : e (other i)*x (other i) = t) : diff D a i e ⬝ᵥ x = D*(a*s-t) := by
  rw [dot i,diff,at_self,at_other,mul_assoc (D*a),mul_assoc (-D),h₁,h₂]
  ring

theorem diff_obs (he : ∀ i, |e i|=1) (D s t a σ : ℝ) (i : Fin 2) :
    diff D a i e ⬝ᵥ obs D s t a σ i e = σ*(D*F D s t a) := by
  rw [dot i,diff,at_self,at_other]
  simp only [obs,ite_true,ne_other,ite_false,F]
  have hh := coord_square (he i)
  have hk := coord_square (he (other i))
  linear_combination σ*D*a*(radius D s t-2*D*a*s)*hh + σ*D*radius D s t*hk

theorem alternatives (hD : 0 ≤ D) (he : ∀ i, |e i|=1) (h₁ : e i*x i = s)
    (h₂ : e (other i)*x (other i) = t) (ha : Feasible D s t a) (hσ : |σ|=1) :
    let m := focus D a σ i e
    let d := diff D a i e
    let B := update (prior 2 D) x (obs D s t a σ i e)
    populated B ∧ m+d ∈ B i ∧ m-d ∈ B i := by
  let B := update (prior 2 D) x (obs D s t a σ i e)
  have h : focus D a σ i e+diff D a i e ∈ B i ∧ focus D a σ i e-diff D a i e ∈ B i := by
    rw [show B = _ from rfl,updated_pair]
    constructor
    · intro j
      rcases cases i j with rfl|rfl
      · simp only [focus,diff,at_self,abs_mul,hσ,he,abs_of_nonneg hD,abs_of_nonneg ha.pos,
          abs_of_nonneg (sub_nonneg.mpr ha.top)]
        exact le_of_eq (by ring)
      simp [focus,diff,abs_mul,he,abs_of_nonneg hD]
    rw [diff_self _ _ _ _ _ h₁ h₂,abs_of_nonneg ha.lower]
    have hm : focus D a σ i e ⬝ᵥ x = σ*e i*(D*(1-a))*s := by
      rw [dot i,focus,at_self,at_other,zero_mul,add_zero,mul_assoc _ (e i) (x i),h₁]
    rw [hm,show obs D s t a σ i e i - σ*e i*(D*(1-a))*s =
      σ*e i*(1-D*(a*s-t)) by simp only [obs,ite_true,radius];ring,abs_mul,abs_mul,hσ,he,
      abs_of_nonneg (sub_nonneg.mpr ha.upper)]
    linarith
  refine ⟨?_,h⟩
  intro j
  rcases cases i j with rfl|rfl
  · exact ⟨_,h.1⟩
  let j := other i
  refine ⟨(-(σ*e j)*D) • e,?_,?_⟩
  · intro k
    simp [abs_mul,he,hσ,abs_of_nonneg hD]
  rw [smul_dotProduct,smul_eq_mul,sign_eval i _ _ h₁ h₂]
  have ho : obs D s t a σ i e (other i) = σ*e j * (-radius D s t) :=
    by simp [obs,j]
  rw [ho,show -(σ*e j)*D*(s+t)-σ*e j*(-radius D s t) = σ*e j by unfold radius;ring,
    abs_mul,he,hσ,one_mul]

