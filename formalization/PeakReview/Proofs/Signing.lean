module

public import PeakReview.Proofs.Stop

/-! Diagonal sign changes and the scaled finite controller from Theorem 7.2. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ} {σ : Vec n} {A : Plant n} {w : Noise n} {K : Policy n}

theorem signed_sq (h : ∀ i, |σ i| = 1) (i : Fin n) : σ i * σ i = 1 := by
  rw [← sq,← sq_abs, h i, one_pow]

theorem signed_invol (h : ∀ i, |σ i| = 1) (x : Vec n) : signed σ (signed σ x) = x := by
  ext i
  rw [signed,signed,← mul_assoc,signed_sq h,one_mul]

theorem signed_norm (h : ∀ i, |σ i| = 1) (x : Vec n) : ‖signed σ x‖ = ‖x‖ := by
  have hb (z : Vec n) : ‖signed σ z‖ ≤ ‖z‖ := by
    rw [norm_iff (norm_nonneg _)]
    intro i
    rw [signed,abs_mul,h,one_mul]
    exact abs_coord _ _
  exact le_antisymm (hb x) (by simpa only [signed_invol h] using hb (signed σ x))

theorem signed_add (σ x y : Vec n) : signed σ (x+y) = signed σ x + signed σ y := by
  ext; simp [signed,mul_add]

theorem signed_mul (h : ∀ i, |σ i| = 1) (A : Plant n) (x : Vec n) :
    conjugate σ A *ᵥ signed σ x = signed σ (A *ᵥ x) := by
  ext i
  change ∑ j, σ i * A i j * σ j * (σ j * x j) = σ i * ∑ j, A i j * x j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_assoc _ (σ j), ← mul_assoc (σ j),signed_sq h,one_mul,mul_assoc]

theorem signed_fits (h : ∀ i, |σ i| = 1) (ha : fits (prior n D) A) :
    fits (prior n D) (conjugate σ A) := by
  intro i j
  simpa [conjugate,abs_mul,h] using ha i j

theorem sign_abs (a : ℝ) : |StatePeaks.sign a| = 1 := outward_abs a

theorem restart_legal {u v : Vec n} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖signed (fun i => StatePeaks.sign (u i) * StatePeaks.sign (v i)) v - u‖ ≤ 1 := by
  rw [norm_iff zero_le_one]
  intro i
  have h1 := (abs_coord _ i).trans hu
  have h2 := (abs_coord _ i).trans hv
  change |outwardUnit (u i) * outwardUnit (v i) * v i - u i| ≤ 1
  rw [mul_assoc,outward_mul]
  rw [abs_le]
  have h3 := abs_le.mp h1
  unfold outwardUnit
  split <;> constructor <;> linarith [abs_nonneg (v i)]

theorem scale_limits (hD : 0 < D) (K : Policy n) :
    1 ≤ prefixScale D K ∧ prefixScale D K ≤ 1 + factor n / D := by
  have := div_pos (factor_pos n) hD
  unfold prefixScale
  dsimp only
  split <;> constructor <;> linarith

theorem scale_stays {K : Policy n} (h : ‖K [0]‖ ≤ 1 ∨ 1 + factor n / D ≤ ‖K [0]‖) :
    prefixScale D K = 1 := by
  unfold prefixScale
  dsimp only
  rw [ite_eq_right]
  rcases h with h|h <;> intro hc <;> linarith [hc.1,hc.2]

theorem scaled_eq (h : ‖K [0]‖ ≤ 1 ∨ 1 + factor n / D ≤ ‖K [0]‖) : scaled D K = K := by
  funext l
  simp [scaled,scale_stays h]

theorem scaled_cross (hD : 0 < D) (h : 1 < ‖K [0]‖) :
    1 + factor n / D ≤ ‖scaled D K [0]‖ := by
  have hρ := div_pos (factor_pos n) hD
  rw [show scaled D K [0] = prefixScale D K • K [0] by simp [scaled],
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (scale_limits hD K).1)]
  by_cases he : ‖K [0]‖ < 1 + factor n / D
  · rw [show prefixScale D K = 1 + factor n / D from ite_eq_left ⟨h,he⟩]
    exact le_mul_of_one_le_right (by linarith) h.le
  · rw [scale_stays (.inr (le_of_not_gt he)),one_mul]
    exact le_of_not_gt he

theorem scaled_state (hD : 0 < D) (K : Policy n) (A : Plant n) (w : Noise n) (t : ℕ) :
    state (scaled D K) A w 0 t =
      prefixScale D K • state K A (fun i => (prefixScale D K)⁻¹ • w i) 0 t := by
  let r := prefixScale D K
  let f := fun x : Vec n => r⁻¹ • x
  have hr : r ≠ 0 := (zero_lt_one.trans_le (scale_limits hD K).1).ne'
  have hl (l) : lastState (l.map f) = f (lastState l) := by
    have he := List.getLastD_map (f := f) (l := l) (a := (0 : Vec n))
    rw [show f 0 = 0 by simp [f]] at he
    exact he
  have hp (i) : (path (scaled D K) A w 0 i).map f = path K A (fun j => f (w j)) 0 i := by
    induction i with
    | zero => simp [path,f]
    | succ i ih =>
      rw [path, path, List.map_append, List.map_singleton, ← ih, hl]
      congr 2
      simp only [scaled, f, smul_add, mulVec_smul]
      rw [inv_smul_smul₀ hr]
  change _ = r • lastState (path K A (fun i => f (w i)) 0 t)
  rw [← hp, hl]
  exact (smul_inv_smul₀ hr _).symm

theorem scaled_cost (hD : 0 < D) (K : Policy n) (T : ℕ) :
    through D (scaled D K) T ≤ ENNReal.ofReal (prefixScale D K) * through D K T := by
  apply cost_le
  intro A ha w hw t ht
  have hr := (scale_limits hD K).1
  have hp := zero_le_one.trans hr
  have hv : legal (fun i => (prefixScale D K)⁻¹ • w i) := by
    intro i
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg hp]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr)).trans (hw i)
  rw [scaled_state hD, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, ENNReal.ofReal_mul hp]
  exact mul_le_mul_right (state_le_cost ha hv ht) _

