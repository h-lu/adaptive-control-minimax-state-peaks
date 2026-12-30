module

public import PeakReview.Proofs.Midpoint
public import PeakReview.Proofs.Cost

/-! Scalar optimum from the single most recent cut. Both laws are treated on their own paths. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ} {F : Rows 1} {A : Plant 1} {w : Noise 1} {K : Policy 1}

@[simp] theorem dot_one (a x : Vec 1) : a ⬝ᵥ x = a 0 * x 0 := by
  simp [dotProduct]

theorem scalar_center (hf : good D F) (x : Vec 1) (h : K = functional 1 D ∨ K = coefficient 1 D)
    (l : List (Vec 1)) (hl : F = rowsAt (prior 1 D) K l) (hx : x = lastState l)
    {B : ℝ} (hb : ∀ f ∈ F 0, ∀ g ∈ F 0, |(f 0 - g 0) * x 0| ≤ 2 * B) :
    ∀ a ∈ F 0, |a 0 * x 0 + K l 0| ≤ B := by
  subst F x
  intro a ha
  let x := lastState l
  let S := rowsAt (prior 1 D) K l 0
  obtain ⟨hn, hs, _, _⟩ := hf 0
  have endpts (z : Vec 1) : ∃ f ∈ S, ∃ g ∈ S,
      mid (evals S z) = (f 0 * z 0 + g 0 * z 0) / 2 ∧
      g 0 * z 0 ≤ a 0 * z 0 ∧ a 0 * z 0 ≤ f 0 * z 0 := by
    obtain ⟨f, hf, ef⟩ := (eval_compact hs z).sSup_mem (eval_ne hn z)
    obtain ⟨g, hg, eg⟩ := (eval_compact hs z).sInf_mem (eval_ne hn z)
    change f ⬝ᵥ z = sSup (evals S z) at ef
    change g ⬝ᵥ z = sInf (evals S z) at eg
    refine ⟨f, hf, g, hg, ?_⟩
    rw [← dot_one, ← dot_one, ← dot_one, ef, eg]
    exact ⟨rfl, eval_bounds hs ha z⟩
  rcases h with h|h
  · have he : K l = predict (rowsAt (prior 1 D) K l) x := by
      subst K; exact functional_eq (pop_of_good hf)
    obtain ⟨f, hf, g, hg, em, elo, ehi⟩ := endpts x
    rw [he]
    change |a 0 * x 0 + -mid (evals S x)| ≤ B
    rw [em, abs_le]
    dsimp [x] at *
    constructor <;> linarith [(abs_le.mp (hb f hf g hg)).2]
  · have he : K l = coefficients (rowsAt (prior 1 D) K l) x := by
      subst K; exact coefficient_eq (pop_of_good hf)
    obtain ⟨f, hf, g, hg, em, elo, ehi⟩ := endpts (axis 0)
    rw [he]
    change |a 0 * x 0 + -(center S ⬝ᵥ x)| ≤ B
    rw [dot_one, center, em, abs_le]
    simp only [axis, ↓reduceIte, mul_one, x]
    simp only [axis, ↓reduceIte, mul_one] at elo ehi
    have hm := abs_le.mp (hb f hf g hg)
    rcases le_total 0 (lastState l 0) with h|h
    · constructor <;> linarith [mul_le_mul_of_nonneg_right elo h, mul_le_mul_of_nonneg_right ehi h]
    · constructor <;> linarith [mul_le_mul_of_nonpos_right elo h, mul_le_mul_of_nonpos_right ehi h]

/-- Both surviving scalar coefficients obey the previous prediction bound
and differ from the actual next state by at most one. -/
theorem scalar_cut {f g u x y : ℝ} (_hD : 0 ≤ D) (hf : |f| ≤ D) (hg : |g| ≤ D)
    (pf : |f*x+u| ≤ D*|x|) (pg : |g*x+u| ≤ D*|x|)
    (sf : |f*x+u-y| ≤ 1) (sg : |g*x+u-y| ≤ 1) :
    |(f-g)*y| ≤ 2*D := by
  let d := |f-g| / 2
  have hd : 0 ≤ d := by unfold d; positivity
  have hdD : d ≤ D := by unfold d; linarith [abs_sub f g]
  have ht : d * |x| ≤ 1 := by
    dsimp [d]
    rw [div_mul_eq_mul_div, ← abs_mul, div_le_iff₀ (by norm_num : (0:ℝ)<2), abs_le]
    rw [abs_le] at sf sg
    constructor <;> linarith
  have hy : |y| ≤ D * |x| + 1 - 2*(d * |x|) := by
    dsimp [d]
    rw [div_mul_eq_mul_div, ← abs_mul]
    rw [abs_le] at pf pg sf sg ⊢
    rcases le_total 0 ((f-g)*x) with h|h
    · rw [abs_of_nonneg h]; constructor <;> linarith
    · rw [abs_of_nonpos h]; constructor <;> linarith
  have hs := mul_le_mul_of_nonneg_left hy hd
  have hf' : d * |y| ≤ D := by
    have hc : d + (D - 2*d)*(d*|x|) ≤ D := by
      by_cases h : D-2*d ≤ 0
      · exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h
          (mul_nonneg hd (abs_nonneg _)))).trans hdD
      · nlinarith [mul_le_mul_of_nonneg_left ht (le_of_not_ge h)]
    linarith
  rw [abs_mul]
  unfold d at hf'
  linarith

theorem scalar_peak (hD : 0 ≤ D) (h : K = functional 1 D ∨ K = coefficient 1 D) :
    peak D K ≤ ENNReal.ofReal (1+D) := by
  apply peak_le
  intro A ha w hw t
  let l := path K A w 0
  let x := state K A w 0
  let G := fun t => rowsAt (prior 1 D) K (l t)
  have hg (t) : good D (G t) := good_path K 0 (prior_good _ hD) ha hw t
  have hfit (t) : fits (G t) A := fits_path K 0 ha hw t
  have hc (t) : ∀ f ∈ G t 0, |f 0 * x t 0 + K (l t) 0| ≤ D * |x t 0| := by
    refine scalar_center (hg t) _ h _ rfl rfl ?_
    intro f hf g hg'
    have h1 := (hg t 0).2.2.2 hf 0
    have h2 := (hg t 0).2.2.2 hg' 0
    rw [abs_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith [abs_sub (f 0) (g 0)]
  have hr (t) : ∀ f ∈ G t 0, ∀ g ∈ G t 0, |(f 0 - g 0) * x t 0| ≤ 2*D := by
    intro f hf g hg'
    cases t with
    | zero => simp [x, hD]
    | succ t =>
      have hu : G (t+1) = update (G t) (x t) (x (t+1) - K (l t)) := by
        dsimp only [G,l]
        rw [path_succ, rows_snoc _ _ (path_ne K A w 0 t)]
        rfl
      rw [hu] at hf hg'
      apply scalar_cut (u := K (l t) 0) (x := x t 0) hD
        ((hg t 0).2.2.2 hf.1 0) ((hg t 0).2.2.2 hg'.1 0) (hc t f hf.1) (hc t g hg'.1)
      · simpa only [dot_one, Pi.sub_apply, sub_sub_eq_add_sub] using hf.2
      · simpa only [dot_one, Pi.sub_apply, sub_sub_eq_add_sub] using hg'.2
  cases t with
  | zero => simpa using (show (0:ℝ) ≤ 1+D by linarith)
  | succ t =>
    have hb := scalar_center (hg t) (x t) h (l t) rfl rfl (hr t) _ (hfit t 0)
    rw [state_succ, norm_iff (by linarith)]
    intro i
    fin_cases i
    change |A 0 ⬝ᵥ x t + K (l t) 0 + w t 0| ≤ _
    rw [dot_one, add_comm (1:ℝ)]
    exact (abs_add_le _ _).trans (add_le_add hb ((abs_coord _ _).trans (hw t)))

theorem scalar : Claim.scalar := by
  intro D hD
  have hl : ENNReal.ofReal (1+D) ≤ gamma 1 D := by simpa using gamma_lower (n := 1) le_rfl hD
  have hf := scalar_peak (K := functional 1 D) hD (.inl rfl)
  have hc := scalar_peak (K := coefficient 1 D) hD (.inr rfl)
  exact ⟨le_antisymm ((allValue_le_cost _).trans hf) hl,
    le_antisymm (hf.trans hl) (allValue_le_cost _),
    le_antisymm (hc.trans hl) (allValue_le_cost _)⟩

