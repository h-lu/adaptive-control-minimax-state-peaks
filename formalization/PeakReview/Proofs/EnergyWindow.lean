module

public import PeakReview.Proofs.Products
public import PeakReview.Proofs.Project
public import PeakReview.Proofs.Polynomial

/-! Trace bounds on all the cofactors of the energy window. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Energy

variable {j k : ℕ} {d z : ℕ → Vec n} {a : ℝ}

theorem minor_le (U : Matrix (Fin k) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (ha : 0 ≤ a) (hu : ∑ i, eu (U i)^2 ≤ a^2) (hv : ∀ i, eu (Vᵀ i) ≤ 1) :
    |(U * V).det| ≤ bTerm a k := by
  by_cases hk : k = 0
  · subst k
    rw [det_eq_one_of_card_eq_zero (by simp)]
    simp [bTerm]
  have hp : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h1 : (U * Uᵀ).det ≤ (a^2/k)^k := by
    apply gram_le U (by positivity)
    rw [mul_div_cancel₀ _ hp.ne']
    simpa only [eu_sq] using hu
  have h2 : (Vᵀ * Vᵀᵀ).det ≤ 1 := by
    have he (i) : eu (Vᵀ i)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (eu_nonneg _) (hv i) 2
    apply le_trans (gram_le Vᵀ zero_le_one ?_) (by simp)
    simpa [eu_sq] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  apply le_of_sq_le_sq _ (b_nonneg ha _)
  rw [sq_abs,b_sq]
  have h := product_gram U Vᵀ
  rw [transpose_transpose] at h h2
  exact h.trans ((mul_le_of_le_one_right (gram_nonneg _) h2).trans h1)

def Q (z : ℕ → Vec n) (i : ℕ) := max 1 (eu (z i))

theorem Q_pos (z : ℕ → Vec n) (i) : 0 < Q z i := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem normalized (z : ℕ → Vec n) (j k : ℕ) (i : Fin k) :
    eu ((windowZ z (Q z) j k)ᵀ i) ≤ 1 := by
  let t := j+i.val.succ
  have he : (windowZ z (Q z) j k)ᵀ i = (Q z t)⁻¹ • z t := by
    ext; simp [windowZ,t,div_eq_inv_mul]
  rw [he,eu_smul,abs_inv,abs_of_pos (Q_pos _ _),←div_eq_inv_mul,div_le_one (Q_pos _ _)]
  exact le_max_right _ _

structure Estimates (d z : ℕ → Vec n) (a : ℝ) : Prop where
  total : ∀ T, ∑ i ∈ Finset.range T, eu (d i)^2 ≤ a^2
  step : ∀ i, |Q z (i+1) - d i ⬝ᵥ z i| ≤ 1
  past : ∀ i, ∀ j < i, |d i ⬝ᵥ z j| ≤ 2

theorem Estimates.subsum (h : Estimates d z a) (j k : ℕ) (i : Fin (k+1)) :
    ∑ l, eu (((windowU d j k).submatrix i.succAbove id) l)^2 ≤ a^2 := by
  apply le_trans _ (h.total (j+k+1))
  refine Finset.sum_le_sum_of_injOn (fun l => j+(i.succAbove l).val) ?_ ?_
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  · intro x _ y _ hxy
    exact Fin.succAbove_right_injective (p := i) (Fin.ext (Nat.add_left_cancel hxy))
  · intro b hb
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_range.mpr (by have := (i.succAbove l).isLt; omega)

theorem Estimates.first (h : Estimates d z a) (j k : ℕ) :
    ∑ i, |windowP d z (Q z) j k i| ≤ 2*(k:ℝ)+1 := by
  rw [Fin.sum_univ_succ]
  have hu (i : Fin k) : |windowP d z (Q z) j k i.succ| ≤ 2 := by
    simpa [windowP] using h.past (j+i.val.succ) j (by omega)
  have hb : |windowP d z (Q z) j k 0| ≤ 1 := by simpa [windowP] using h.step j
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at ht
  linarith

theorem Estimates.block_le (h : Estimates d z a) (ha : 0 ≤ a) (j : ℕ) :
    let k := n-j
    |(block d z (Q z) j).det| ≤ (2*(k:ℝ)+1)*bTerm a k := by
  intro k
  let U := windowU d j k
  let V := windowZ z (Q z) j k
  let p := windowP d z (Q z) j k
  rw [block_product d z (Q z) (show n-j = k from rfl),front_expand]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.first j k) (b_nonneg ha _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have he : (U * V).submatrix i.succAbove id = U.submatrix i.succAbove id * V := by
    ext; simp [Matrix.mul_apply]
  change |(-1:ℝ)^i.val*p i*((U * V).submatrix i.succAbove id).det| ≤ |p i| * _
  rw [he,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact mul_le_mul_of_nonneg_left (minor_le _ V ha (h.subsum j k i) (normalized z _ _)) (abs_nonneg _)

theorem Estimates.fin (h : Estimates d z a) (hn : 1 ≤ n) (ha : 0 ≤ a) :
    eu (z (n+1)) ≤ budget n a := by
  let f := fun k : ℕ => (2*(k:ℝ)+1)*bTerm a k
  apply le_trans (show eu (z (n+1)) ≤ Q z (n+1) from le_max_right _ _)
  rw [window n hn d z (Q z) (fun _ _ => Q_pos _ _)]
  apply le_trans _ (Finset.sum_range_reflect f (n+1)).le
  exact Finset.sum_le_sum fun j _ => by
    rw [Nat.add_sub_cancel]
    exact (le_abs_self _).trans (h.block_le ha j)


theorem Estimates.pad (h : Estimates d z a) (h0 : z 0 = 0) (t : ℕ) :
    Estimates (fun i => padded d (t+i)) (fun i => padded z (t+i)) a := by
  constructor
  · intro T
    have hc (M) : ∑ i ∈ Finset.range (n+1+M), eu (padded d i)^2 ≤ a^2 := by
      rw [Finset.sum_range_add,Finset.sum_eq_zero (fun i hi => by
        simp [padded,Finset.mem_range.mp hi]),zero_add]
      simpa only [padded, Nat.not_lt.mpr (Nat.le_add_right (n+1) _), ↓reduceIte,
        Nat.add_sub_cancel_left] using h.total M
    apply le_trans _ (hc (t+T))
    refine Finset.sum_le_sum_of_injOn (fun i => t+i) ?_ ?_
      (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    · exact (add_right_injective t).injOn
    · intro b hb
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hb
      replace hl := Finset.mem_range.mp hl
      exact Finset.mem_range.mpr (by omega)
  · intro i
    by_cases hi : t+i < n+1
    · have he : padded z (t+(i+1)) = 0 := by
        rw [padded]
        split
        · rfl
        rwa [show t+(i+1)-(n+1) = 0 by omega]
      simp only [Q,he];simp [padded,hi]
    simpa [Q,padded,hi,show ¬t+(i+1)<n+1 by omega,
      show t+(i+1)-(n+1) = t+i-(n+1)+1 by omega] using h.step (t+i-(n+1))
  · intro i j hj
    by_cases he : t+j < n+1
    · simp [padded,he]
    simpa [padded,he,show ¬t+i < n+1 by omega] using h.past (t+i-(n+1)) (t+j-(n+1)) (by omega)

theorem Estimates.bound (h : Estimates d z a) (hn : 1 ≤ n) (ha : 0 ≤ a) (h0 : z 0 = 0) (t : ℕ) :
    eu (z t) ≤ budget n a := by
  simpa only [padded, Nat.not_lt.mpr (Nat.le_add_left (n+1) t), ↓reduceIte,
    Nat.add_sub_cancel] using (h.pad h0 t).fin hn ha

