module

public import PeakReview.Proofs.WindowBound
public import PeakReview.Proofs.Witness

/-! Uniform all-time bounds with arbitrary initial states. Short windows are padded on the left. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D b : ℝ} {x d : ℕ → Vec n}

def padded (x : ℕ → Vec n) (t : ℕ) : Vec n :=
  if t < n+1 then 0 else x (t-(n+1))

theorem pad_respects (hD : 0 ≤ D) (hb : 1 ≤ b) (hx : ‖x 0‖ ≤ b)
    (hd : ∀ i, ‖d i‖ ≤ D ∧ d i ⬝ᵥ x i = max 1 ‖x (i+1)‖ - 1 ∧
      ∀ j < i, i-n ≤ j → |d i ⬝ᵥ x j| ≤ 1) (t : ℕ) :
    respects D (fun i => padded d (t+i))
      (fun i => b⁻¹ • padded x (t+i)) (fun i => max b ‖padded x (t+i)‖ / b) := by
  have hb' : 0 < b := by linarith
  have hp (l : ℕ) : 0 < max b ‖padded x l‖ / b :=
    div_pos (lt_of_lt_of_le hb' (le_max_left _ _)) hb'
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    refine ⟨hp _, ?_⟩
    dsimp only
    by_cases hi : t+i < n+1
    · have hnext : ‖padded x (t+(i+1))‖ ≤ b := by
        rw [padded]
        split
        · simpa using hb'.le
        · rwa [show t+(i+1)-(n+1) = 0 by omega]
      rw [max_eq_left hnext, div_self hb'.ne', padded, ite_eq_left hi]
      simp [hD]
    · have he : padded x (t+(i+1)) = x (t+i-(n+1)+1) := by
        rw [padded, ite_eq_right (by omega), show t+(i+1)-(n+1) = t+i-(n+1)+1 by omega]
      obtain ⟨h1,h2,_⟩ := hd (t+i-(n+1))
      rw [he]
      simp only [padded, hi, ↓reduceIte]
      refine ⟨h1, ?_⟩
      rw [dotProduct_smul, smul_eq_mul, h2, ← div_eq_inv_mul, ← sub_div, abs_div,
        abs_of_pos hb', div_le_iff₀ hb', one_mul, abs_le]
      have := norm_nonneg (x (t+i-(n+1)+1))
      constructor <;> cases le_total b ‖x (t+i-(n+1)+1)‖ with
      | inl h => rw [max_eq_right h, max_eq_right (hb.trans h)]; linarith
      | inr h =>
        rw [max_eq_left h]
        linarith [max_le hb h, le_max_left (1:ℝ) ‖x (t+i-(n+1)+1)‖]
  · intro i _ _
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hb', ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (le_max_right _ _) hb'.le
  · intro i hi j hj
    dsimp only
    by_cases he : t+j < n+1
    · simp [padded, he]
    simp only [padded, he, show ¬t+i < n+1 by omega, ↓reduceIte]
    rw [dotProduct_smul, smul_eq_mul, ← div_eq_inv_mul, abs_div, abs_of_pos hb',
      div_le_iff₀ hb', one_mul]
    exact ((hd _).2.2 _ (by omega) (by omega)).trans hb

theorem poly_bound (hn : 1 ≤ n) (hD : 0 ≤ D) (hb : 1 ≤ b) (hx : ‖x 0‖ ≤ b)
    (hd : ∀ i, ∃ d : Vec n, ‖d‖ ≤ D ∧ d ⬝ᵥ x i = max 1 ‖x (i+1)‖ - 1 ∧
      ∀ j < i, i-n ≤ j → |d ⬝ᵥ x j| ≤ 1) (t : ℕ) : ‖x t‖ ≤ b * poly n D := by
  choose d hd using hd
  have h := window_sum hn hD (pad_respects hD hb hx hd t)
  simp only [padded, Nat.not_lt.mpr (Nat.le_add_left (n+1) t), ↓reduceIte,
    Nat.add_sub_cancel] at h
  rw [div_le_iff₀ (by linarith : 0 < b), mul_comm] at h
  exact (le_max_right _ _).trans h

theorem poly_peak (hn : 1 ≤ n) (hD : 0 ≤ D) {K : Policy n}
    (hk : K = functional n D ∨ K = recent n D) :
    peak D K ≤ ENNReal.ofReal (poly n D) := by
  apply peak_le
  intro A ha w hw t
  have hwit := witnesses n hn D hD K hk A w ha hw
  rw [← one_mul (poly n D)]
  apply poly_bound hn hD le_rfl (x := state K A w 0) (by simp) _ t
  intro i
  obtain ⟨d,h1,h2,h3⟩ := hwit i
  exact ⟨d,h1,h2,fun j hj hk => h3 _ hj (.inr hk)⟩

theorem stateBound : Claim.stateBound := by
  intro n hn D hD F hf x
  refine ⟨exists_fits (pop_of_good hf), norm_le_allValue (pop_of_good hf),
    functional n D, allCost_le ?_⟩
  intro A ha w hw t
  have hA : fits (prior n D) A := fun i => (hf i).2.2.2 (ha i)
  apply ENNReal.ofReal_le_ofReal
  refine poly_bound hn hD (le_max_left _ _) (x := state (functional n D) A w x)
    (by rw [state_zero]; exact le_max_right _ _) ?_ t
  intro i
  obtain ⟨d,h1,h2,h3⟩ := centered_path_witness hn hD hA hw x (functional n D) i 0
    (by rw [List.drop_zero]; exact functional_eq (pop_of_fits (fits_path _ _ hA hw _)))
  exact ⟨d,h1,h2,fun j hj _ => h3 _ hj (Nat.zero_le _)⟩

theorem allValue_finite (hn : 1 ≤ n) (hD : 0 ≤ D) {F : Rows n} (hf : good D F) (x : Vec n) :
    allValue F x ≠ ⊤ := by
  obtain ⟨K,hk⟩ := (stateBound n hn D hD F hf x).2.2
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((allValue_le_cost K).trans hk)

theorem gamma_finite (hn : 1 ≤ n) (hD : 0 ≤ D) : gamma n D ≠ ⊤ :=
  allValue_finite hn hD (prior_good n hD) 0

theorem values : Claim.values := by
  intro n hn D hD
  have h0 : V n 0 D = 0 := by
    rw [V, value_zero (pop_of_good (prior_good n hD)), norm_zero, ENNReal.ofReal_zero]
  refine ⟨⟨fun _ => 0⟩, ⟨0, fits_zero n hD⟩, ⟨0, legal_zero n⟩, h0, V_one hn hD,
    value_mono _ _, fun T => ⟨value_le_all, ne_top_of_le_ne_top (gamma_finite hn hD) value_le_all⟩,
    one_gamma hn hD, gamma_finite hn hD, allCost_eq _ _, ?_⟩
  rintro rfl
  exact cost_zero_radius hn

