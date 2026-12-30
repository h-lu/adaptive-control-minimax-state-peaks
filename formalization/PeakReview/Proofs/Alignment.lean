module

public import PeakReview.Proofs.PairData

/-! Direction of the eliminated observation and the gain from opposite signs. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

variable {X Y M N : ℝ}

theorem same_product (hn : N ≠ 0) :
    X * (M * (Y / N)) = (X*Y*N*M) / N^2 := by field_simp

theorem product_dir (hn : N ≠ 0) :
    (Y/N)*X = sign (X*Y*N)* |X| * |Y/N| := by
  have he : (Y/N)*X = X*Y*N/N^2 := by field_simp
  have hp : sign (X*Y*N)* |X*Y*N| = X*Y*N := by
    rw [←show sign (X*Y*N)*(X*Y*N) = |X*Y*N| from outward_mul _,←mul_assoc,
      coord_square (show |sign (X*Y*N)|=1 from outward_abs _),one_mul]
  rw [mul_assoc, mul_comm |X|,←abs_mul,he,abs_div,abs_of_pos (sq_pos_of_ne_zero hn),
    ←mul_div_assoc,hp]

theorem opposite_abs (h : X*Y < 0) : |X-Y| = |X|+|Y| := by
  rcases mul_neg_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [abs_of_pos hx, abs_of_neg hy, abs_of_pos (by linarith : 0 < X-Y)];ring
  rw [abs_of_neg hx, abs_of_pos hy, abs_of_neg (by linarith : X-Y < 0)];ring

theorem aligned_abs (h : 0 < X*Y) (h' : |X| ≤ |Y|) : |X-Y| = |Y|-|X| := by
  rcases mul_pos_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [abs_of_pos hx,abs_of_pos hy] at h' ⊢
    rw [abs_of_nonpos (by linarith : X-Y ≤ 0)];ring
  rw [abs_of_neg hx,abs_of_neg hy] at h' ⊢
  rw [abs_of_nonneg (by linarith : 0 ≤ X-Y)];ring

theorem alignment (hf : f ≤ 1) (hn : 0 < |N|)
    (ha : 1/2 ≤ a ∨ (0 < X*Y*M*N ∧ |N| * |X| ≤ |M| * |Y|)) :
    (f-2*a)* |X-M*(Y/N)| ≤ (f-2*a)*(|M| * |Y/N|-|X|)-
      2*(if 1/2 ≤ a ∧ X*Y*N*M < 0 then (2*a-1)* |X| else 0) := by
  have hn' := abs_pos.mp hn
  rw [←abs_mul]
  split
  next h =>
    have hp : X*(M*(Y/N)) < 0 := by
      rw [same_product hn']
      exact div_neg_of_neg_of_pos h.2 (sq_pos_of_ne_zero hn')
    rw [opposite_abs hp]
    nlinarith only [mul_le_mul_of_nonneg_right hf (abs_nonneg X)]
  next =>
    rcases ha with ha|⟨hp,hb⟩
    · rw [mul_zero,sub_zero]
      apply mul_le_mul_of_nonpos_left _ (by linarith)
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    rw [aligned_abs,mul_zero,sub_zero]
    · rw [same_product hn']
      exact div_pos (by linarith) (sq_pos_of_ne_zero hn')
    rw [abs_mul,abs_div,←mul_div_assoc,le_div_iff₀ hn,mul_comm]
    exact hb

