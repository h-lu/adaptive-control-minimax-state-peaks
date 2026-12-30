module

public import PeakReview.Proofs.LoopBounds

/-! The normalized window ends with the auxiliary plant image only when the switch is one step early. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Augment

open Cap

variable {D : ℝ} {M : Plant n} {d : Vec n} {z u : ℕ → Vec n} {k i j : ℕ}

variable {x : ℕ → Vec n} {t s : ℕ} {N : Plant n}

def scaleAt (D : ℝ) (i : ℕ) (v : Vec n) := (D^i)⁻¹ • v

def obs (D : ℝ) (N : Plant n) (x : ℕ → Vec n) (t s i : ℕ) :=
  scaleAt D i (if t+i < s then x (t+i+1) else N *ᵥ x (t+i))

def act (D : ℝ) (u : ℕ → Vec n) (t s i : ℕ) :=
  scaleAt D i (if t+i < s then u (t+i) else 0)

def scalePlant (D : ℝ) (N : Plant n) := D⁻¹ • N

theorem scaled_plant (hD : 0 < D) (hn : fits (prior n D) N) :
    fits (prior n 1) (scalePlant D N) := by
  intro i j
  rw [scalePlant,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hD,←div_eq_inv_mul]
  exact (div_le_one hD).mpr (hn i j)

theorem scale_flow (hD : 1 ≤ D) (hi : t+i < s)
    (he : ∀ j < s, ‖x (j+1) - u j - N *ᵥ x j‖ ≤ 1) :
    ∃ e : Vec n, D*‖e‖ ≤ 1 ∧ obs D N x t s (i+1) =
      scalePlant D N *ᵥ obs D N x t s i + act D u t s (i+1) + e := by
  have hp := zero_lt_one.trans_le hD
  have hs : scalePlant D N *ᵥ obs D N x t s i = scaleAt D (i+1) (N *ᵥ x (t+i+1)) := by
    rw [scalePlant,obs,ite_eq_left hi,scaleAt,scaleAt,mulVec_smul,smul_mulVec,smul_smul,
      pow_succ,mul_inv]
  rw [hs,obs,act,Nat.add_assoc t i 1]
  split
  next h =>
    let e := x (t+(i+1)+1) - u (t+(i+1)) - N *ᵥ x (t+(i+1))
    refine ⟨scaleAt D (i+1) e,?_,?_⟩
    · rw [scaleAt,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),←div_eq_inv_mul,
        ←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
      exact (mul_le_of_le_one_right hp.le (he _ h)).trans (le_self_pow₀ hD (by omega))
    unfold e scaleAt
    rw [←smul_add,←smul_add]
    congr 1
    abel
  exact ⟨0,by simp,by simp [scaleAt]⟩

theorem scale_past (hD : 1 ≤ D) (ht : t+n-1 ≤ s)
    (hd : ∀ j < n, |d ⬝ᵥ x (t+j)| ≤ 1) (hi : i+1 < n) :
    |d ⬝ᵥ obs D N x t s i| ≤ 1 := by
  have hp := zero_lt_one.trans_le hD
  rw [obs,ite_eq_left (show t+i<s by omega),scaleAt,dotProduct_smul,smul_eq_mul,
    abs_mul,abs_of_pos (by positivity),Nat.add_assoc]
  exact (mul_le_of_le_one_right (by positivity) (hd _ hi)).trans
    (inv_le_one_of_one_le₀ (one_le_pow₀ hD))

theorem scale_term (hD : 0 < D) (hji : j < i) {c a b : ℝ}
    (hc : |c| ≤ capAlpha n * D^(i-j)) {v w : Vec n}
    (hv : |proj M d k (scaleAt D j v)| ≤ a)
    (hw : |proj M d k (scaleAt D j w)| ≤ b) :
    |proj M d k (scaleAt D i (c • (v-w)))| ≤ capAlpha n*(a+b) := by
  have he : scaleAt D i (c • (v-w)) =
      (c/D^(i-j)) • (scaleAt D j v - scaleAt D j w) := by
    unfold scaleAt
    rw [←smul_sub,smul_smul,smul_smul]
    congr 1
    field_simp
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel hji.le,mul_comm]
  rw [he,proj_smul,proj_sub,abs_mul,abs_div,abs_of_pos (pow_pos hD (i-j))]
  exact mul_le_mul ((div_le_iff₀ (by positivity)).mpr hc)
    ((abs_sub _ _).trans (add_le_add hv hw)) (abs_nonneg _) (alpha_pos _).le

theorem scale_pred (h : Large n D)
    (hl : ∀ j ∈ available D x (t+i), t ≤ j)
    (hu : t+i < s → u (t+i) = -∑ j ∈ available D x (t+i),
      takeCap D x (t+i) j • (x (j+1) - u j)) (hi : i < n) :
    Pred M d (obs D N x t s) (act D u t s) i := by
  intro k a b ha hb hz hv
  have hal := alpha_pos n
  by_cases ht : t+i < s
  · rw [act,ite_eq_left ht,hu ht,scaleAt,smul_neg,Finset.smul_sum,proj_neg,abs_neg,proj_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    let I := available D x (t+i)
    have hc : I.card ≤ n := by
      have hu : I ⊆ Finset.Ico t (t+i) := fun j hj => Finset.mem_Ico.mpr ⟨hl j hj,available_lt hj⟩
      exact (Finset.card_le_card hu).trans (by rw [Nat.card_Ico,Nat.add_sub_cancel_left];exact hi.le)
    apply le_trans (b := ∑ _j ∈ I, capAlpha n*(a+b))
    · apply Finset.sum_le_sum
      intro j hj
      have hj1 := hl j hj
      have hj2 := available_lt hj
      have hc' := (capDuality n h.n2 D h.pos x (t+i)).1.1.2 j hj
      rw [show t+i-j = i-(j-t) by omega] at hc'
      have hz' := hz (j-t) (by omega)
      have hv' := hv (j-t) (by omega)
      rw [obs,Nat.add_sub_of_le hj1,ite_eq_left (hj2.trans ht)] at hz'
      rw [act,Nat.add_sub_of_le hj1,ite_eq_left (hj2.trans ht)] at hv'
      exact scale_term h.pos (by omega) hc' hz' hv'
    rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
  rw [act,ite_eq_right ht,scaleAt,smul_zero,proj_zero,abs_zero]
  positivity

