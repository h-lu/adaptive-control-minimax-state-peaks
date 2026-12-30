module

public import PeakReview.Proofs.CapCramer

/-! Uniform large-radius thresholds and the backward bounds on a large window. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Cap

variable {D : ℝ} {x : ℕ → Vec n} {t j : ℕ} {a : ℕ → ℝ} {d : Vec n}

def L (n : ℕ) := (n:ℝ)+1
def U (n : ℕ) := L n ^ n
def B (n : ℕ) := n.factorial * U n ^ n

theorem L_one (n : ℕ) : 1 ≤ L n := le_add_of_nonneg_left (Nat.cast_nonneg _)
theorem L_pos (n : ℕ) : 0 < L n := zero_lt_one.trans_le (L_one _)
theorem U_one (n : ℕ) : 1 ≤ U n := one_le_pow₀ (L_one _)
theorem U_pos (n : ℕ) : 0 < U n := zero_lt_one.trans_le (U_one _)
theorem B_one (n : ℕ) : 1 ≤ B n :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos _) (one_le_pow₀ (U_one n))

theorem alpha_B (n : ℕ) : 8*n*B n ≤ capAlpha n := le_max_left _ _
theorem alpha_J (n : ℕ) : 2*J₀ n*L n^(n+2) ≤ capAlpha n := le_max_right _ _

structure Large (n : ℕ) (D : ℝ) : Prop where
  n2 : 2 ≤ n
  one : 1 ≤ D
  error : capAlpha n * U n ≤ D
  reset : U n * (1+n*K₀ n) < D
  minor : (n.factorial/capDelta n) * n.factorial < capDelta n * D

theorem eventually_large (hn : 2 ≤ n) : ∀ᶠ D : ℝ in atTop, Large n D := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (capAlpha n * U n),
    eventually_gt_atTop (U n * (1+n*K₀ n)),
    eventually_gt_atTop ((n.factorial/capDelta n) * n.factorial / capDelta n)]
    with D hD he hr hm
  rw [div_lt_iff₀ (delta_pos _),mul_comm D] at hm
  exact ⟨hn,hD,he,hr,hm⟩

theorem Large.pos (h : Large n D) : 0 < D := zero_lt_one.trans_le h.one
theorem Large.n1 (h : Large n D) : 1 ≤ n := le_trans (by decide) h.n2

structure Track (D : ℝ) (x d : ℕ → Vec n) : Prop where
  growth : ∀ i, magnitude (x (i+1)) ≤ 1+n*D*‖x i‖
  step : ∀ i, magnitude (x (i+1)) ≤ L n * D * magnitude (x i)
  norm : ∀ i, ‖d i‖ ≤ D
  now : ∀ i, d i ⬝ᵥ x i = magnitude (x (i+1))-1
  prev : ∀ i, ∀ j ∈ available D x i,
    |d i ⬝ᵥ x j| ≤ 1 + magnitude (x (i+1))/(capAlpha n * D^(i-j))
  full : ∀ i, (∃ s ≤ i, largeMinor x s) → ∀ j < i, |d i ⬝ᵥ x j| ≤ 1

def Split (F : Rows n) (v : Vec n) :=
  ∃ i, ∃ f ∈ F i, ∃ g ∈ F i, ∃ r ∈ Set.Icc (0 : ℝ) 1, v = (r/2) • (f-g)

theorem tracked (h : Large n D) {A : Plant n} {w : Noise n}
    (ha : fits (prior n D) A) (hw : legal w) :
    let K := capped n D
    let x := state K A w 0
    ∃ d, Track D x d ∧ ∀ i, (∃ s ≤ i, largeMinor x s) → Split (info D K A w i) (d i) := by
  intro K x
  have hr := cappedRows n h.n2 D h.one A w ha hw
  choose d hd he hp hs using fun i => (hr i).2.2
  exact ⟨d,⟨fun i => (hr i).1,fun i => ((hr i).2.1.trans' (hr i).1),hd,he,hp,
    fun i hi => (hs i hi).1⟩,fun i hi => (hs i hi).2⟩

variable {d : ℕ → Vec n} {i k : ℕ}

theorem Track.forward (h : Large n D) (hr : Track D x d) (i k : ℕ) :
    magnitude (x (i+k)) ≤ L n ^ k * D^k * magnitude (x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc]
    apply (hr.step _).trans
    apply (mul_le_mul_of_nonneg_left ih (mul_pos (L_pos n) h.pos).le).trans
    rw [pow_succ,pow_succ]
    exact le_of_eq (by ring)

def R (x : ℕ → Vec n) (t i : ℕ) := magnitude (x (t+i+1))

theorem R_pos (x : ℕ → Vec n) (t i : ℕ) : 0 < R x t i := mag_pos _

def Big (D : ℝ) (x : ℕ → Vec n) (t : ℕ) := D^n ≤ R x t n

theorem backward (h : Large n D) (hr : Track D x d) (hb : Big D x t) (hi : i ≤ n) :
    D^i ≤ U n * R x t i := by
  have h1 := hr.forward h (t+i+1) (n-i)
  rw [show t+i+1+(n-i)=t+n+1 by omega] at h1
  apply le_of_mul_le_mul_right _ (pow_pos h.pos (n-i))
  rw [←pow_add,Nat.add_sub_of_le hi]
  apply (le_trans hb h1).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (L_one _) (Nat.sub_le n i)) (mag_pos _).le) (pow_pos h.pos _).le

theorem no_reset (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (hj : 1 ≤ j) (hn : j ≤ n) : K₀ n / D < ‖x (t+j)‖ := by
  by_contra! he
  rw [le_div_iff₀ h.pos,mul_comm] at he
  have hc : R x t j ≤ 1+n*K₀ n := (hr.growth _).trans (by
    rw [mul_assoc];exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))
  have hh := (le_self_pow₀ h.one (show j ≠ 0 by omega)).trans (backward h hr hb hn)
  exact h.reset.not_ge (hh.trans (mul_le_mul_of_nonneg_left hc (U_pos n).le))

theorem active (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (h0 : j = 0 → K₀ n / D < ‖x t‖) (hji : j < i) (hi : i ≤ n) :
    t+j ∈ available D x (t+i) := by
  rw [available,Finset.mem_filter,Finset.mem_range]
  refine ⟨by omega,by omega,?_⟩
  intro k hk
  obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
  by_cases he : k = t
  · subst k;exact h0 (by omega)
  rw [show k = t+(k-t) by omega]
  exact no_reset h hr hb (by omega) (by omega)

