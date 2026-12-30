module

public import PeakReview.Proofs.ActualCaps

/-! Signed axis elimination and pairing of two differences about the same older row. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p : Point} {i j : Fin 2} {K : Policy 2}

namespace Terminal

open Cuts

variable {h : Later} {d : ℕ} {I : Family} {q g e m w σ : ℝ} {L f v δ : Point} {S : Set Point} {F : Rows 2}

theorem axis_cut (hσ : |σ| = 1) (hc : ∀ i, |f i| ≤ u i) (hl : e ≤ f ⬝ᵥ z)
    (L : Point) : σ*(f ⬝ᵥ L) ≤ axisDual L z u e σ := by
  have hb : σ*(f ⬝ᵥ L) ≤ u 0*|L 0|+u 1*|L 1| := by
    apply (le_abs_self _).trans
    rw [abs_mul,hσ,one_mul]
    exact Slab.box_bound (hc 0) (hc 1) L
  have he (i : Fin 2) (hi : z i ≠ 0) (hs : σ*L i/z i ≤ 0) :
      σ*(f ⬝ᵥ L) ≤ (u (1-i)*|cross L z|-e*|L i|)/|z i| := by
    have hx : 1-i = other i := by fin_cases i <;> decide
    rw [hx]
    exact Slab.sign_cut hσ hi ((Slab.dot_index f L z i).le.trans
      (mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _))) hl hs
  unfold axisDual
  dsimp only
  have h0 : σ*(f ⬝ᵥ L) ≤ (if z 0 ≠ 0 ∧ σ*L 0/z 0 ≤ 0 then
      min (u 0*|L 0|+u 1*|L 1|) ((u (1-0)*|cross L z|-e*|L 0|)/|z 0|)
      else u 0*|L 0|+u 1*|L 1|) := by
    split
    next h => exact le_min hb (he 0 h.1 h.2)
    exact hb
  split
  next h => exact le_min h0 (he 1 h.1 h.2)
  exact h0

def oldLow (h : Later) (I : Family) :=
  |h.v I.row|-1 + if I = .second then 0 else h.g
def oldExtra (h : Later) (I : Family) :=
  oldLow h I + if I = .star then h.g/2 else 0

theorem old_pair (hp : ∀ j, |p j| ≤ caps h I j) (hu : ∀ j, |u j| ≤ 1)
    (hp' : oldExtra h I ≤ p ⬝ᵥ h.z) (hu' : oldLow h I ≤ u ⬝ᵥ h.z) (L : Point) :
    |(p-u) ⬝ᵥ L| ≤ oldPair h I L := by
  have h₁ (s : ℝ) (hs : |s|=1) :
      s*((p-u) ⬝ᵥ L) ≤ axisDual L h.z (caps h I) (oldExtra h I) s +
        axisDual L h.z ![1,1] (oldLow h I) (-s) := by
    have hc : ∀ i, |u i| ≤ (![1,1] : Point) i := by intro i;fin_cases i <;> exact hu _
    rw [sub_dotProduct,mul_sub,sub_eq_add_neg,←neg_mul]
    exact add_le_add (axis_cut hs hp hp' L) (axis_cut (by rw [abs_neg,hs]) hc hu' L)
  have he := h₁ 1 abs_one
  have hh := h₁ (-1) (by norm_num)
  rw [one_mul] at he
  rw [neg_one_mul] at hh
  exact abs_le'.mpr ⟨le_max_of_le_left he,le_max_of_le_right hh⟩

