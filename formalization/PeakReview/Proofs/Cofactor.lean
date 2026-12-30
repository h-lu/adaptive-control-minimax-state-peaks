module

public import PeakReview.Proofs.Cube

/-! A normalized cofactor row which annihilates the earlier states (Section 6.1). -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Attack

variable {t : ℕ} (x : ℕ → Vec n)

/-- Newest state first. The column index j represents time t−j. -/
def hist (x : ℕ → Vec n) (t : ℕ) : Matrix (Fin n) (Fin t) ℝ :=
  Matrix.of fun i j => x (t-j.val) i

def minor (x : ℕ → Vec n) {t : ℕ} (s : Fin t → Fin n) : ℝ :=
  ((hist x t).submatrix s id).det

def largest (x : ℕ → Vec n) (t : ℕ) : ℝ :=
  ⨆ s : Fin t → Fin n, |minor x s|

theorem minor_le (s : Fin t → Fin n) : |minor x s| ≤ largest x t :=
  le_ciSup (Set.finite_range (fun r : Fin t → Fin n => |minor x r|)).bddAbove s

theorem max_minor (hn : 1 ≤ n) (t : ℕ) :
    ∃ s : Fin t → Fin n, largest x t = |minor x s| := by
  have : Nonempty (Fin t → Fin n) := ⟨fun _ => ⟨0,hn⟩⟩
  obtain ⟨s,_,hs⟩ := Finset.univ.exists_max_image
    (fun s : Fin t → Fin n => |minor x s|) Finset.univ_nonempty
  exact ⟨s,le_antisymm (ciSup_le fun i => hs _ (Finset.mem_univ _)) (minor_le x s)⟩

theorem largest_one (hn : 1 ≤ n) : largest x 1 = ‖x 1‖ := by
  have h (s : Fin 1 → Fin n) : minor x s = x 1 (s 0) := by
    rw [minor, Matrix.det_fin_one]; rfl
  obtain ⟨s,hs⟩ := max_minor x hn 1
  obtain ⟨i,hi⟩ := norm_attained hn (x 1)
  apply le_antisymm
  · rw [hs,h]
    exact abs_coord _ _
  · rw [← hi, ← h (fun _ => i)]
    exact minor_le x _

theorem inj_minor {s : Fin t → Fin n} (h : minor x s ≠ 0) : Function.Injective s := by
  intro i j he
  by_contra hd
  exact h (Matrix.det_zero_of_row_eq hd (by ext; simp [he]))

def cof (x : ℕ → Vec n) {t : ℕ} (s : Fin (t+1) → Fin n) (i : Fin (t+1)) : ℝ :=
  (-1 : ℝ)^i.val * minor x (s ∘ i.succAbove)

def gradient (x : ℕ → Vec n) {t : ℕ} (s : Fin (t+1) → Fin n) : Vec n :=
  fun l => ∑ i, if s i = l then cof x s i else 0

theorem grad_apply (s : Fin (t+1) → Fin n) (hs : Function.Injective s) (i : Fin (t+1)) :
    gradient x s (s i) = cof x s i := by
  unfold gradient
  simp [hs.eq_iff]

theorem grad_bound (s : Fin (t+1) → Fin n) (hs : Function.Injective s) (l : Fin n) :
    |gradient x s l| ≤ largest x t := by
  by_cases h : ∃ i, s i = l
  · obtain ⟨i,rfl⟩ := h
    rw [grad_apply x s hs, cof, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact minor_le _ _
  · push Not at h
    simp only [gradient,h,↓reduceIte,Finset.sum_const_zero,abs_zero]
    exact (abs_nonneg _).trans (minor_le x (s ∘ (0 : Fin (t+1)).succAbove))

theorem grad_dot (s : Fin (t+1) → Fin n) (z : Vec n) :
    gradient x s ⬝ᵥ z = (front (z ∘ s) ((hist x t).submatrix s id)).det := by
  rw [front_expand, dotProduct]
  simp only [gradient,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have e : (((hist x t).submatrix s id).submatrix i.succAbove id).det =
      minor x (s ∘ i.succAbove) := rfl
  rw [e]
  simp [cof, ite_mul, mul_right_comm]

theorem grad_current (s : Fin (t+1) → Fin n) :
    gradient x s ⬝ᵥ x (t+1) = minor x s := by
  rw [grad_dot, minor]
  congr 1
  ext i j
  cases j using Fin.cases <;> simp [hist]

theorem grad_past (s : Fin (t+1) → Fin n) {j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    gradient x s ⬝ᵥ x j = 0 := by
  rw [grad_dot]
  let i : Fin t := ⟨t-j,by omega⟩
  apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero i)
  intro l
  rw [front_succ, front_zero, submatrix_apply, hist, of_apply]
  simp [i,show t-(t-j)=j by omega]

theorem normalized (hn : 1 ≤ n) (hb : 0 < largest x t) (ha : 0 < largest x (t+1)) :
    ∃ v : Vec n, ‖v‖ ≤ 1 ∧ (∀ j, 1 ≤ j → j ≤ t → v ⬝ᵥ x j = 0) ∧
      v ⬝ᵥ x (t+1) = largest x (t+1) / largest x t := by
  obtain ⟨s,hs⟩ := max_minor x hn (t+1)
  have hi := inj_minor x (s := s) (abs_pos.mp (ha.trans_eq hs))
  let c := outwardUnit (minor x s) / largest x t
  refine ⟨c • gradient x s, ?_, ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,show |c| = 1 / largest x t by
      unfold c; rw [abs_div, outward_abs, abs_of_pos hb]]
    rw [one_div,inv_mul_le_iff₀ hb,mul_one]
    exact (norm_iff hb.le).mpr (grad_bound x s hi)
  · intro j hj hjt
    rw [smul_dotProduct,grad_past x s hj hjt,smul_zero]
  · rw [smul_dotProduct,smul_eq_mul,grad_current,hs]
    unfold c
    rw [div_mul_eq_mul_div,outward_mul]

theorem grad_new (s : Fin t → Fin n) (k : Fin n) (hk : ∀ i, s i ≠ k) :
    gradient x (Fin.cons k s) k = minor x s := by
  simp only [gradient,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hk,↓reduceIte,
    Finset.sum_const_zero,add_zero,cof,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
  rw [show (Fin.cons k s : Fin (t+1) → Fin n) ∘ Fin.succ = s by ext; simp]

theorem grad_old (e k : Fin n) (h : e ≠ k) :
    gradient x (Fin.cons k (fun _ : Fin 1 => e)) e = -x 1 k := by
  simp [gradient,Fin.sum_univ_two, Ne.symm h,cof,minor,hist,
    show Fin.succAbove (1 : Fin 2) 0 = 0 from rfl]

