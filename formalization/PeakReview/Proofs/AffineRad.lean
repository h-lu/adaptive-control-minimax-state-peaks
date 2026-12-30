module

public import PeakReview.Proofs.CenterTools

/-! Midpoints and radii under arbitrary scalar affine changes, including reversals. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

theorem affine_rad {I J : Set ℝ} (hn : I.Nonempty) (hc : IsCompact I)
    (he : J = (fun t => a*t+b) '' I) :
    mid J = a*mid I+b ∧ rad J = |a| *rad I := by
  have hi := hc.sInf_mem hn
  have hs := hc.sSup_mem hn
  have h₁ : a*sInf I+b ∈ J := he.symm ▸ Set.mem_image_of_mem _ hi
  have h₂ : a*sSup I+b ∈ J := he.symm ▸ Set.mem_image_of_mem _ hs
  unfold mid rad
  rcases le_total 0 a with ha|ha
  · have hl : IsLeast J (a*sInf I+b) := by
      refine ⟨h₁,?_⟩
      rw [he]
      rintro _ ⟨v,hv,rfl⟩
      exact add_le_add_left (mul_le_mul_of_nonneg_left (csInf_le hc.bddBelow hv) ha) _
    have hu : IsGreatest J (a*sSup I+b) := by
      refine ⟨h₂,?_⟩
      rw [he]
      rintro _ ⟨v,hv,rfl⟩
      exact add_le_add_left (mul_le_mul_of_nonneg_left (le_csSup hc.bddAbove hv) ha) _
    rw [hl.csInf_eq,hu.csSup_eq,abs_of_nonneg ha];constructor <;> ring
  have hl : IsLeast J (a*sSup I+b) := by
    refine ⟨h₂,?_⟩
    rw [he]
    rintro _ ⟨v,hv,rfl⟩
    exact add_le_add_left (mul_le_mul_of_nonpos_left (le_csSup hc.bddAbove hv) ha) _
  have hu : IsGreatest J (a*sInf I+b) := by
    refine ⟨h₁,?_⟩
    rw [he]
    rintro _ ⟨v,hv,rfl⟩
    exact add_le_add_left (mul_le_mul_of_nonpos_left (csInf_le hc.bddBelow hv) ha) _
  rw [hl.csInf_eq,hu.csSup_eq,abs_of_nonpos ha];constructor <;> ring

theorem affine_eval {S : Set Point} {e : Point → Point} (hn : S.Nonempty) (hc : IsCompact S)
    (he : ∀ p, e p ⬝ᵥ y = a*(p ⬝ᵥ x)+b) :
    mid (evals (e '' S) y) = a*mid (evals S x)+b ∧ rad (evals (e '' S) y) = |a| *rad (evals S x) := by
  refine affine_rad (eval_ne hn x) (eval_compact hc x) ?_
  simp only [evals,Set.image_image,he]

