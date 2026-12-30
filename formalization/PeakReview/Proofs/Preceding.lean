module

public import PeakReview.Proofs.MinorSize

/-! If the window does not start at a reset, it immediately follows one. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Cap

variable {D : ℝ} {x : ℕ → Vec n} {t j : ℕ} {a : ℕ → ℝ} {d : Vec n}

variable {d : ℕ → Vec n} {i k : ℕ}

theorem K_one (n : ℕ) : 1 ≤ K₀ n := by
  have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos _
  unfold K₀ J₀
  have h := one_le_mul_of_one_le_of_one_le (L_one n) (one_le_pow₀ hf (n := 2))
  unfold L at h
  linarith

theorem before_growth (h : Large n D) (hr : Track D x d)
    (ht : K₀ n/D < ‖x t‖) (hi : i ≤ n) :
    R x (t+1) i ≤ L n^(n+2)*D^(i+1)*(D*‖x t‖) := by
  have hv := K_one n
  rw [div_lt_iff₀ h.pos,mul_comm] at ht
  have h0 : magnitude (x (t+1)) ≤ L n * (D*‖x t‖) :=
    (hr.growth _).trans (by unfold L; linarith)
  have hp := h.pos
  have hl := L_pos n
  have hu := hr.forward h (t+1) (i+1)
  have h1 := hu.trans (mul_le_mul_of_nonneg_left h0 (by positivity))
  rw [R,Nat.add_assoc (t+1) i 1]
  apply h1.trans
  calc
    _ = L n^(i+2)*D^(i+1)*(D*‖x t‖) := by rw [pow_succ _ (i+1)];ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (L_one _) (by omega)) (by positivity)) (by positivity)

def width (n : ℕ) (z : ℝ) := 1 + L n^(n+2)*z / capAlpha n

theorem before_eval (h : Large n D) (hr : Track D x d) (hb : Big D x (t+1))
    (h0 : K₀ n/D < ‖x (t+1)‖) (ht : K₀ n/D < ‖x t‖) (hi : i ≤ n) :
    |d (t+1+i) ⬝ᵥ x t| ≤ width n (D*‖x t‖) := by
  have hm : t ∈ available D x (t+1+i) := by
    rw [available,Finset.mem_filter,Finset.mem_range]
    refine ⟨by omega,by omega,?_⟩
    intro j hj
    obtain ⟨hj1,hj2⟩ := Finset.mem_Icc.mp hj
    by_cases he : j = t
    · subst j;exact ht
    by_cases he' : j = t+1
    · subst j;exact h0
    rw [show j=t+1+(j-(t+1)) by omega]
    exact no_reset h hr hb (by omega) (by omega)
  apply (hr.prev _ _ hm).trans
  rw [show t+1+i-t=i+1 by omega,width]
  apply add_le_add le_rfl
  have hp := h.pos
  have ha := alpha_pos n
  apply (div_le_div_of_nonneg_right (before_growth h hr ht hi) (by positivity)).trans_eq
  field_simp

theorem before_bound (h : Large n D) (hr : Track D x d) (hb : Big D x (t+1))
    (h0 : K₀ n/D < ‖x (t+1)‖) (ht : K₀ n/D < ‖x t‖) :
    D*‖x t‖ ≤ J₀ n * width n (D*‖x t‖) := by
  obtain ⟨a,ha⟩ := active_mass h hr hb h0
  have hp := h.pos
  have hl := L_pos n
  have hal := alpha_pos n
  have hw : 0 ≤ width n (D*‖x t‖) := by unfold width;positivity
  have hf := fact_pos n
  have hc := cramer_bound (M := W d (t+1) a) (v := x t) h.n1 hp.le hw
    (fun _ j => (abs_coord _ j).trans (hr.norm _))
    (fun i => before_eval h hr hb h0 ht (Nat.le_of_lt_succ (a.succAbove i).isLt))
  apply le_of_mul_le_mul_right _ (pow_pos hp (n-1))
  calc
    _ = ‖x t‖ * D^n := by
      rw [mul_comm D, mul_assoc,←pow_succ',Nat.sub_add_cancel h.n1]
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
    _ = 4*((n:ℝ)+1) * (‖x t‖ * |(W d (t+1) a).det| * |(V x (t+1)).det|) := by
      unfold mass;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hc (V_bound x (t+1)) (abs_nonneg _) (by positivity)) (by positivity)
    _ = _ := by unfold J₀;ring

theorem preceding (h : Large n D) (hr : Track D x d) (hb : Big D x (t+1))
    (h0 : K₀ n/D < ‖x (t+1)‖) : ‖x t‖ ≤ K₀ n / D := by
  by_contra! ht
  have he := before_bound h hr hb h0 ht
  have ha := alpha_pos n
  have hp := h.pos
  have hl := mul_le_mul_of_nonneg_right (alpha_J n) (norm_nonneg (x t))
  have hs : 2*J₀ n * (L n^(n+2) * (D*‖x t‖) / capAlpha n) ≤ D*‖x t‖ := by
    field_simp; linarith
  rw [div_lt_iff₀ hp,K₀] at ht
  unfold width at he
  linarith

theorem local_indices (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (hi : t ≤ i) (hj : j ∈ available D x i) : t ≤ j := by
  by_contra! he
  have hu := (Finset.mem_filter.mp hj).2.2
  have ht := hu t (Finset.mem_Icc.mpr ⟨he.le,hi⟩)
  cases t with
  | zero => omega
  | succ t =>
    exact (preceding h hr hb ht).not_gt (hu t (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))

