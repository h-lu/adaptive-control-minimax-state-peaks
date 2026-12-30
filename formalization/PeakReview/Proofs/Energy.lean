module

public import PeakReview.Proofs.Increments
public import PeakReview.Proofs.Observed

/-! Proposition 6.3 on the original trajectories of the minimum-energy law. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Energy

def normalize (x : Vec n) := (Real.sqrt n)⁻¹ • x

variable {D : ℝ} {K : Policy n} {A : Plant n} {w : Noise n} {M : ℕ → Plant n}

theorem sqrt_pos (hn : 1 ≤ n) : 0 < Real.sqrt n :=
  Real.sqrt_pos.mpr (by exact_mod_cast hn)

theorem normalized_le (hn : 1 ≤ n) {x : Vec n} {b : ℝ} (hb : 0 ≤ b) (hx : ‖x‖ ≤ b) :
    eu (normalize x) ≤ b := by
  rw [normalize,eu_smul,abs_inv,abs_of_pos (sqrt_pos hn),←div_eq_inv_mul,
    div_le_iff₀ (sqrt_pos hn),mul_comm]
  exact eu_bound hb hx

theorem split_eu (hn : 1 ≤ n) (x : Vec n) :
    eu x = Real.sqrt n * eu (normalize x) := by
  rw [normalize,eu_smul,abs_inv,abs_of_pos (sqrt_pos hn),mul_inv_cancel_left₀ (sqrt_pos hn).ne']

theorem system_of_estimates (hn : 1 ≤ n)
    (hm : ∀ i, fits (info D K A w i) (M i))
    (hu : ∀ i, command K A w i = -(M i *ᵥ state K A w 0 i))
    (hb : ∀ T, ∑ i ∈ Finset.range T, sqFrob (M (i+1) - M i) ≤ (n*D)^2) :
    System (fun i => normalize (state K A w 0 i)) (fun i => M (i+1)-M i) (n*D) := by
  refine ⟨by simp [normalize],hb,?_,?_⟩
  · intro i
    have he := info_residual (hm (i+1)) (Nat.lt_succ_self i)
    rw [hu,sub_neg_eq_add] at he
    simp only [normalize,mulVec_smul,←smul_sub,sub_mulVec]
    apply normalized_le hn zero_le_one
    rw [show ∀ a b c : Vec n, a - (b - c) = a+c-b by intros; abel]
    exact he
  · intro i j hj
    have hmi : fits (info D K A w i) (M (i+1)) :=
      fun l => info_sub (Nat.le_succ i) l (hm _ l)
    rw [normalize, mulVec_smul]
    exact normalized_le hn (by norm_num) (info_difference hmi (hm i) hj)

theorem next_bound (hn : 1 ≤ n) (hD : 0 ≤ D) (ha : fits (prior n D) A) (hw : legal w)
    (i : ℕ) (hm : Optimal (info D K A w i) (M i))
    (hu : command K A w i = -(M i *ᵥ state K A w 0 i)) :
    ‖state K A w 0 (i+1)‖ ≤ 1 + n*D * eu (normalize (state K A w 0 i)) := by
  let x := state K A w 0 i
  have he : state K A w 0 (i+1) = w i + (A-M i) *ᵥ x := by
    rw [state_succ,sub_mulVec,show K (path K A w 0 i) = _ from hu]
    unfold x; abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add (hw _)
  rw [norm_iff (mul_nonneg (by positivity) (eu_nonneg _))]
  intro l
  have hrow : eu (A l - M i l) ≤ eu (A l) := by
    apply le_of_sq_le_sq _ (eu_nonneg _)
    exact (hm.2 l _ (fits_path K 0 ha hw i l)).trans (sub_le_self _ (sq_nonneg _))
  apply (eu_cauchy (A l - M i l) x).trans
  apply (mul_le_mul_of_nonneg_right (hrow.trans (eu_bound hD ((norm_iff hD).mpr (ha l))))
    (eu_nonneg x)).trans
  rw [split_eu hn x,←mul_assoc,show Real.sqrt n * D * Real.sqrt n = n * D by
    rw [mul_right_comm,Real.mul_self_sqrt (by positivity)]]

theorem least_command (D : ℝ) (A : Plant n) (w : Noise n) (i : ℕ) :
    let K := leastEnergy n D
    command K A w i = -(leastMatrix (info D K A w i) *ᵥ state K A w 0 i) :=
  compile n (fun o x => -(leastMatrix (posterior (prior n D) o) *ᵥ x))
    (path (leastEnergy n D) A w 0 i)

end Energy

open Energy

theorem energy : Claim.energy := by
  intro n hn D hD a K
  have hp : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hD
  have facts (A : Plant n) (w : Noise n) (ha : fits (prior n D) A) (hw : legal w) :
      let F := info D K A w
      let M := fun t => leastMatrix (F t)
      (∀ t, ∃! B, projects (F t) B) ∧
      (∀ T, ∑ t ∈ Finset.range T, sqFrob (M (t+1) - M t) ≤ sqFrob A) ∧ sqFrob A ≤ a^2 := by
    intro F M
    have hg := info_good hD K ha hw
    exact ⟨fun t => (project (hg t)).2,increment F hg (fun i => info_sub (Nat.le_succ i))
      (fits_path K 0 ha hw),frob_bound hD ha⟩
  refine ⟨b_summable hp,peak_le ?_,facts⟩
  intro A wA w hw t
  let M := fun i => leastMatrix (info D K A w i)
  have hm (i) : Optimal (info D K A w i) (M i) := (project (info_good hD K wA hw i)).1
  obtain ⟨_,hb,he⟩ := facts A w wA hw
  have sys := system_of_estimates (M := M) hn (fun i => (hm i).1) (least_command D A w)
    (fun T => (hb T).trans he)
  refine le_min ?_ ?_
  · apply (norm_le_eu _).trans
    rw [split_eu hn]
    exact mul_le_mul_of_nonneg_left (sys.finite hn hp t) (Real.sqrt_nonneg _)
  cases t with
  | zero =>
    have h1 := (eu_nonneg _).trans (sys.finite hn hp 0)
    have h2 := (eu_nonneg _).trans (sys.inf hp 0)
    rw [state_zero,norm_zero]
    exact le_min (by positivity) (by positivity)
  | succ t =>
    apply (next_bound (M := M) hn hD wA hw t (hm t) (least_command D A w t)).trans
    exact le_min (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sys.finite hn hp t) hp))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sys.inf hp t) hp))

