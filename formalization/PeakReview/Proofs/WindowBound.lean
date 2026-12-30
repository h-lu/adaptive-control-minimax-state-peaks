module

public import PeakReview.Proofs.Cube

/-! Bounding all terms of the consecutive-state expansion, with the older-regressor improvement. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ} {d x : ℕ → Vec n} {R : ℕ → ℝ} {j k : ℕ}

def windowP (d x : ℕ → Vec n) (R : ℕ → ℝ) (j k : ℕ) : Vec (k+1) :=
  fun i => (if i.val = 0 then R (j+1) else 0) - d (j+i.val) ⬝ᵥ x j

def windowU (d : ℕ → Vec n) (j k : ℕ) : Matrix (Fin (k+1)) (Fin n) ℝ :=
  Matrix.of fun i => d (j+i.val)

def windowZ (x : ℕ → Vec n) (R : ℕ → ℝ) (j k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i c => x (j+c.val.succ) i / R (j+c.val.succ)

theorem block_product (d x : ℕ → Vec n) (R : ℕ → ℝ) (hk : n - j = k) :
    (block d x R j).det =
    (front (windowP d x R j k) (windowU d j k * windowZ x R j k)).det := by
  have h : tailCols d x R j k = windowU d j k * windowZ x R j k := by
    ext
    simp [tailCols, windowU, windowZ, Matrix.mul_apply, dotProduct, Finset.sum_div, mul_div_assoc]
  rw [block_det d x R j k hk, h]
  rfl

theorem window_entries (h : respects D d x R) (hk : j+k = n) :
    (∀ i, |windowP d x R j k i| ≤ 1) ∧
    (∀ i l, |windowU d j k i l| ≤ D) ∧ (∀ i l, |windowZ x R j k i l| ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold windowP
    split
    · rename_i hi
      rw [hi, Nat.add_zero]
      exact (h.1 j (by omega)).2.2
    · rw [zero_sub, abs_neg]
      exact h.2.2 _ (by omega) _ (by omega)
  · intro i l
    exact (abs_coord (d _) l).trans (h.1 (j+i.val) (by omega)).2.1
  · intro i l
    have hr : 0 < R (j+l.val.succ) := (h.1 (j+l.val) (by omega)).1
    rw [windowZ, of_apply, abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul]
    exact (abs_coord _ _).trans (h.2.1 _ (by omega) (by omega))

theorem window_term (hD : 0 ≤ D) (h : respects D d x R) (j : ℕ) (hj : j ≤ n) :
    let k := n-j
    |(block d x R j).det| ≤ (n.choose k : ℝ) * H (k+1) * H k * D^k := by
  obtain ⟨hp,hu,hz⟩ := window_entries h (Nat.add_sub_of_le hj)
  rw [block_product d x R (j := j) rfl]
  exact front_estimate _ _ _ hp hD hu hz

theorem window_reduced (hD : 0 ≤ D) (h : respects D d x R)
    (v : Vec n) (hv : v ≠ 0) (hb : ∀ i ≤ n, |d i ⬝ᵥ v| ≤ 1) :
    |(block d x R 0).det| ≤ H (n+1) * H n * D^(n-1) / ‖v‖ := by
  obtain ⟨hp,hu,hz⟩ := window_entries h (Nat.zero_add n)
  rw [block_product d x R (j := 0) (Nat.sub_zero n), front_product, abs_mul,
    le_div_iff₀ (norm_pos_iff.mpr hv), mul_right_comm]
  have hr := front_reduced _ _ hp hD hu v hv (fun i => by
    simp only [windowU, Nat.zero_add]; exact hb i.val (by omega))
  exact (mul_le_mul hr (cube_det _ hz) (abs_nonneg _) (mul_nonneg (pow_nonneg hD _) (H_nonneg _))).trans_eq
    (by ring)

theorem window_sum (hn : 1 ≤ n) (hD : 0 ≤ D) (h : respects D d x R) : R (n+1) ≤ poly n D := by
  let f := fun k => (n.choose k : ℝ) * H (k+1) * H k * D^k
  rw [window n hn d x R (fun i hi => (h.1 i hi).1)]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), f (n+1-1-j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Nat.add_sub_cancel]
      exact (le_abs_self _).trans (window_term hD h _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = _ := Finset.sum_range_reflect f _

theorem windowBound : Claim.windowBound := by
  intro n hn D hD d x R h
  exact ⟨window_term hD h, window_sum hn hD h, window_reduced hD h⟩

