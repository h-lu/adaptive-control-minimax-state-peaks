module

public import PeakReview.Proofs.LevelLine

/-! The two coordinate caps and the observation strip give three pairs of inequalities. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Slab

variable {F G : Rows 2} {S T : Set Point} {q e h g m l r w : ℝ} {v f L : Point} {A B C J N M ε X Y low : ℝ}

theorem feasible (hL : L ≠ 0) (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e)
    (h₀ : |X*z 0-C*L 0| ≤ B*|cross L z|+e*|L 0|)
    (h₁ : |X*z 1-C*L 1| ≤ A*|cross L z|+e*|L 1|)
    (hX : |X| ≤ A*|L 0|+B*|L 1|) :
    X ∈ evals (sliced z C A B e) L := by
  let a : Fin 3 → Point := ![axis 0,axis 1,z]
  let c : Vec 3 := ![0,0,C]
  let E : Vec 3 := ![A,B,e]
  have h0 (z : Point) : cross z (axis 0) = -z 1 := by simp [cross,axis]
  have h1 (z : Point) : cross z (axis 1) = z 0 := by simp [cross,axis]
  have h2 (z : Point) : cross (axis 0) z = z 1 := by simp [cross,axis]
  have h3 (z : Point) : cross (axis 1) z = -z 0 := by simp [cross,axis]
  have ha : ∃ i, cross L (a i) ≠ 0 := by
    by_contra! hh
    have hh₀ := hh 0
    have hh₁ := hh 1
    simp [a,h0,h1] at hh₀ hh₁
    apply hL
    funext i
    fin_cases i
    · exact hh₁
    exact hh₀
  have hb (i j) : |c i*cross L (a j)-c j*cross L (a i)-X*cross (a i) (a j)| ≤
      E i*|cross L (a j)|+E j*|cross L (a i)| := by
    have hdiag : cross z z = 0 := by unfold cross;ring
    fin_cases i <;> fin_cases j <;>
      simp [a,c,E,h0,h1,h2,h3,hdiag,axis] <;> try positivity
    · exact hX
    · rw [abs_sub_comm];exact h₁
    · rw [add_comm];exact hX
    · rw [neg_add_eq_sub];exact h₀
    · rw [neg_add_eq_sub,add_comm];exact h₁
    · rw [abs_sub_comm,add_comm];exact h₀
  obtain ⟨f,hf,hh⟩ := on_line a c E ha hb
  have hf₀ := hf 0
  have hf₁ := hf 1
  simp [a,c,E,dot_axis] at hf₀ hf₁
  exact ⟨f,⟨hf₀,hf₁,hf 2⟩,hh⟩

