module

public import PeakReview.Proofs.Cost
public import Mathlib.Topology.Sion

/-! A compact saddle point problem for the capped predictor. The coefficient box includes inactive indices. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Cap

variable {D : ℝ} {x : ℕ → Vec n} {t j : ℕ} {a : ℕ → ℝ} {d : Vec n}

theorem fact_pos (n : ℕ) : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _

theorem J_pos (n : ℕ) : 0 < J₀ n := by
  have := fact_pos n; unfold J₀; positivity

theorem K_pos (n : ℕ) : 0 < K₀ n := mul_pos (by norm_num) (J_pos n)

theorem alpha_pos (n : ℕ) : 0 < capAlpha n := by
  have := J_pos n
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

theorem delta_pos (n : ℕ) : 0 < capDelta n := by
  have := K_pos n
  have := fact_pos n
  unfold capDelta
  exact lt_min (by positivity) (by positivity)

theorem bound_pos (hD : 0 < D) (n t j : ℕ) : 0 < capAlpha n * D^(t-j) :=
  mul_pos (alpha_pos _) (pow_pos hD _)

theorem zero_ok (hD : 0 < D) (x : ℕ → Vec n) (t : ℕ) : capOk D x t 0 :=
  ⟨fun _ _ => rfl,fun j _ => by simpa using (bound_pos hD n t j).le⟩

theorem coeff_set (D : ℝ) (x : ℕ → Vec n) (t : ℕ) :
    let S := {a | capOk D x t a}
    Convex ℝ S ∧ IsCompact S := by
  intro S
  let c := fun j => if j ∈ available D x t then capAlpha n * D^(t-j) else 0
  have he : S = Set.Icc (-c) c := by
    ext b
    constructor
    · rintro ⟨hz,hb⟩
      have h (j) : |b j| ≤ c j := by
        by_cases hj : j ∈ available D x t
        · simpa [c,hj] using hb _ hj
        simp [c,hj,hz j hj]
      exact ⟨fun j => (abs_le.mp (h j)).1,fun j => (abs_le.mp (h j)).2⟩
    rintro ⟨hl,hu⟩
    have h (j) : |b j| ≤ c j := abs_le.mpr ⟨hl j,hu j⟩
    exact ⟨fun j hj => by simpa [c,hj] using h j,fun j hj => by simpa [c,hj] using h j⟩
  rw [he]
  exact ⟨convex_Icc _ _,isCompact_Icc⟩

def pay (D : ℝ) (x : ℕ → Vec n) (t : ℕ) (a : ℕ → ℝ) (d : Vec n) :=
  d ⬝ᵥ x t + ∑ j ∈ available D x t, (|a j| - a j*(d ⬝ᵥ x j))

theorem pay_convex (D : ℝ) (x : ℕ → Vec n) (t : ℕ) (d : Vec n) :
    ConvexOn ℝ {a | capOk D x t a} (fun a => pay D x t a d) := by
  refine ⟨(coeff_set D x t).1,?_⟩
  intro a _ b _ r s hr hs he
  simp only [pay,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  rw [add_add_add_comm,←add_mul,he,one_mul,←Finset.sum_add_distrib]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  have h := abs_add_le (r*a j) (s*b j)
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs] at h
  linarith

theorem pay_concave (hD : 0 < D) (x : ℕ → Vec n) (t : ℕ) (a : ℕ → ℝ) :
    ConcaveOn ℝ (box n D) (pay D x t a) := by
  refine ⟨by rw [box_eq n hD.le];exact convex_closedBall ..,?_⟩
  intro d _ e _ r s _ _ he
  simp only [pay,add_dotProduct,smul_dotProduct,smul_eq_mul,mul_add,Finset.mul_sum]
  rw [add_add_add_comm,←Finset.sum_add_distrib]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  exact le_of_eq (by linear_combination |a j| * he)

theorem saddle (hD : 0 < D) (x : ℕ → Vec n) (t : ℕ) :
    ∃ a, capOk D x t a ∧ ∃ d ∈ box n D,
      IsSaddlePointOn {a | capOk D x t a} (box n D) (pay D x t) a d := by
  have hs := coeff_set D x t
  have hb : Convex ℝ (box n D) ∧ (box n D).Nonempty ∧ IsCompact (box n D) := by
    rw [box_eq n hD.le]
    exact ⟨convex_closedBall ..,⟨0,Metric.mem_closedBall_self hD.le⟩,isCompact_closedBall ..⟩
  apply Sion.exists_isSaddlePointOn ⟨0,zero_ok hD x t⟩ hs.1 hs.2 _
    (fun d _ => (pay_convex D x t d).quasiconvexOn) hb.1 hb.2.1 hb.2.2 _
    (fun a _ => (pay_concave hD x t a).quasiconcaveOn)
  · intro d _
    apply ContinuousOn.lowerSemicontinuousOn
    apply Continuous.continuousOn
    unfold pay
    fun_prop
  · intro a _
    apply ContinuousOn.upperSemicontinuousOn
    apply Continuous.continuousOn
    unfold pay
    fun_prop

