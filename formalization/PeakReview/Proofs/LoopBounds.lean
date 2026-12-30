module

public import PeakReview.Proofs.Loop

/-! The projected state has a uniform bound through order n−2 and a uniform remainder at order n−1. -/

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

def stepError (n : ℕ) := commandBase n^n * stateBase n^n + noiseBound n
def err (n : ℕ) := (n:ℝ) * stepError n + n * (coeffBound n * stateBase n^n)

theorem step_nn (n : ℕ) : 0 ≤ stepError n :=
  add_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (command_one _)) _)
    (pow_nonneg (zero_le_one.trans (state_one _)) _)) (noise_nn _)

theorem err_nn (n : ℕ) : 0 ≤ err n := by
  have := step_nn n
  have := zero_le_one.trans (state_one n)
  unfold err coeffBound
  positivity

variable (h : Loop D M d z u)
include h

theorem Loop.step (hi : i+1 < n) (hk : k < n) :
    |proj M d k (z (i+1)) - proj M d (k+1) (z i)| ≤
      |proj M d k (u (i+1))| + noiseBound n := by
  obtain ⟨e,he,hh⟩ := h.flow i hi
  rw [hh,proj_add,proj_add,proj_succ,add_assoc,add_sub_cancel_left]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (proj_noise h.n1 h.plant h.row he hk))

theorem Loop.states (hi : i+k+1 < n) :
    |proj M d k (z i)| ≤ stateBase n^k := by
  induction k generalizing i with
  | zero => simpa [proj] using h.past _ hi
  | succ k ih =>
    have hp := state_one n
    have ha := zero_le_one.trans hp
    have hu := command_one n
    have hb := h.command_bound (k := k) (pow_nonneg ha k)
      (show i+1 < n by omega) (fun j hj => ih (by omega))
    have he := hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hu (show i+1 ≤ n by omega)) (pow_nonneg ha _))
    have hh := h.step (show i+1 < n by omega) (show k < n by omega)
    have hl := ih (show i+1+k+1 < n by omega)
    have hx := abs_sub_abs_le_abs_sub (proj M d (k+1) (z i)) (proj M d k (z (i+1)))
    rw [abs_sub_comm] at hx
    have hn := le_mul_of_one_le_right (noise_nn n) (one_le_pow₀ hp (n := k))
    rw [pow_succ',show stateBase n * stateBase n^k =
      (1+commandBase n^n + noiseBound n) * stateBase n^k from rfl]
    linarith

theorem Loop.unit_error (hi : i+1+k < n) :
    |proj M d k (z (i+1)) - proj M d (k+1) (z i)| ≤ stepError n := by
  apply (h.step (by omega) (by omega)).trans
  refine add_le_add ?_ le_rfl
  have ha := zero_le_one.trans (state_one n)
  apply (h.command_bound (a := stateBase n^n) (by positivity) (by omega)
    (fun j hj => (h.states (by omega)).trans (pow_le_pow_right₀ (state_one _) (by omega)))).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (command_one _) (by omega)) (by positivity)

theorem Loop.total_error (hi : i+k < n) :
    |proj M d k (z i) - proj M d (i+k) (z 0)| ≤ i * stepError n := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    have h1 := h.unit_error hi
    have h2 := ih (show i+(k+1) < n by omega)
    rw [show i+1+k = i+(k+1) by omega,Nat.cast_succ,add_mul,one_mul,add_comm (_ * stepError n)]
    exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

theorem Loop.final :
    |d ⬝ᵥ z (n-1) - (-1:ℝ)^n * (border M (z 0) d 0).det| ≤ err n := by
  have hn := h.n1
  have ht := h.total_error (show n-1+0 < n by omega)
  simp only [proj,pow_zero,one_mulVec,Nat.add_zero] at ht
  have hs := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) (step_nn n))
  have ha := zero_le_one.trans (state_one n)
  have hb := krylov_bound hn h.plant (pow_nonneg ha n) d (z 0)
    (fun j hj => (h.states (show 0+j+1 < n by omega)).trans (pow_le_pow_right₀ (state_one _) (by omega)))
  exact (abs_sub_le _ _ _).trans (add_le_add hs hb)

