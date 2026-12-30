module

public import PeakReview.Proofs.BalancedHull

/-! Balanced sign levels and translated sections of the octahedron. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Balanced

variable {K C P G H X Y t B : ℝ} {d p Z V : Vec 4}

structure Gaps (Z : Vec 4) (G K C : ℝ) : Prop where
  pos : 0 < G
  h : Z 2 ≤ Z 1
  f : Z 3 ≤ Z 2
  low : G ≤ C
  small : C = Z 0-Z 1 - (Z 2-Z 3)
  large : K = Z 0-Z 1 + 2*(Z 1-Z 2) + (Z 2-Z 3)

def W (Z : Vec 4) := fiber (flat 1) Z 0

theorem Gaps.le (h : Gaps Z G K C) : C ≤ K := by linarith [h.small,h.large,h.h,h.f]
theorem Gaps.first (h : Gaps Z G K C) : 0 < Z 0-Z 1 :=
  by linarith [h.small,h.low,h.pos,h.f]

theorem Gaps.max_row (h : Gaps Z G K C) : e₁ ⬝ᵥ Z = K := by
  simp [e₁,dotProduct,Fin.sum_univ_four]
  linarith [h.large]

theorem Gaps.six_bound (h : Gaps Z G K C) (hp : p ∈ six) : C ≤ |p ⬝ᵥ Z| := by
  have h1 : C ≤ |e₁ ⬝ᵥ Z| := by rw [h.max_row];exact h.le.trans (le_abs_self _)
  have h2 : C ≤ |e₂ ⬝ᵥ Z| := by
    apply le_trans _ (le_abs_self _)
    simp [e₂,dotProduct,Fin.sum_univ_four]
    linarith [h.small,h.f]
  have h3 : C ≤ |e₃ ⬝ᵥ Z| := by
    apply le_trans _ (le_abs_self _)
    simp [e₃,dotProduct,Fin.sum_univ_four]
    linarith [h.small]
  rcases six_cases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | assumption | rwa [neg_dotProduct,abs_neg]

def functionalZ (Z : Vec 4) : Vec 4 →ₗ[ℝ] ℝ where
  toFun p := p ⬝ᵥ Z
  map_add' := fun p r => add_dotProduct p r Z
  map_smul' := fun a p => smul_dotProduct a p Z

theorem Gaps.keep (h : Gaps Z G K C) (ha : |a| ≤ C) (hp : p ∈ W Z) :
    p ∈ halfDiff (fiber (flat 1) Z a) := by
  have hs := offCenter 4 six (functionalZ Z) a
  dsimp only at hs
  rw [octa_hull] at hs
  exact (hs (fun _ => flat_neg) (fun _ hv => ha.trans (h.six_bound hv))) ▸
    (show p ∈ levelSet (flat 1) (functionalZ Z) 0 from hp)

theorem W_mass (h : d ∈ W Z) {j : Fin 4} (hj : |d j| = 1) : 2 ≤ mass d := by
  have hsum := h.1.2
  rw [dotProduct_comm,dot_one,← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
  have hm : ∑ i ∈ Finset.univ.erase j, d i = -d j := by linarith
  have he := Finset.abs_sum_le_sum_abs d (Finset.univ.erase j)
  rw [hm,abs_neg,hj] at he
  rw [mass,← Finset.add_sum_erase _ _ (Finset.mem_univ j),hj]
  linarith

