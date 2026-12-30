module

public import PeakReview.Proofs.LeadingWindow

/-! Combining the two switch times and the initial segment into a policy bound uniform in time. -/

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

variable {A : Plant n} {w : Noise n} {t : ℕ} {f : ℕ → Vec n}

theorem long_window (h : Large n D) (ha : fits (prior n D) A) (hw : legal w)
    (hr : Track D (state (capped n D) A w 0) f)
    (hs : ∀ i, (∃ s ≤ i, largeMinor (state (capped n D) A w 0) s) →
      Split (info D (capped n D) A w i) (f i)) (t : ℕ) :
    let x := state (capped n D) A w 0
    magnitude (x (t+n+1)) ≤ mainTerm n D + total n * D^(n-1) := by
  intro x
  have hp := one_le_pow₀ h.one (n := n-1)
  by_cases hb : Big D x t
  · obtain ⟨s,he,ht⟩ := timing h hr hb
    have hz : |f (t+n) ⬝ᵥ x (t+n)| ≤ mainTerm n D + costError n * D^(n-1) := by
      rcases he with rfl|rfl
      · exact before_last h ha hw hr hb ht
      exact at_last h ha hw hr hb ht (hs _ ⟨_,le_rfl,ht.1⟩)
    have hw' := (le_abs_self _).trans hz
    have hr' : f (t+n) ⬝ᵥ x (t+n) = magnitude (x (t+n+1))-1 := hr.now _
    unfold total
    linarith [mul_nonneg (U_pos n).le (pow_pos h.pos (n-1)).le]
  apply ((le_of_not_ge hb).trans (main_ge h)).trans
  exact le_add_of_nonneg_right (mul_pos (total_pos n) (pow_pos h.pos _)).le

theorem short_window (h : Large n D) (hr : Track D (state (capped n D) A w 0) f)
    (ht : t ≤ n) : magnitude (state (capped n D) A w 0 t) ≤ U n * D^(n-1) := by
  have hp := one_le_pow₀ h.one (n := n-1)
  cases t with
  | zero =>
    simpa [magnitude] using one_le_mul_of_one_le_of_one_le (U_one n) hp
  | succ t =>
    have h1 := hr.growth 0
    simp only [state_zero,norm_zero,mul_zero,add_zero] at h1
    rw [Nat.add_comm]
    apply (hr.forward h 1 t).trans
    have hD := h.pos
    have hL := L_pos n
    apply (mul_le_of_le_one_right (by positivity) h1).trans
    exact mul_le_mul (pow_le_pow_right₀ (L_one n) (by omega : t ≤ n))
      (pow_le_pow_right₀ h.one (by omega)) (by positivity) (U_pos n).le

theorem leading (h : Large n D) :
    peak D (capped n D) ≤ ENNReal.ofReal (mainTerm n D + total n * D^(n-1)) := by
  apply peak_le
  intro A ha w hw t
  obtain ⟨f,hr,hs⟩ := tracked h ha hw
  apply (mag_norm _).trans
  rcases le_or_gt t n with ht|ht
  · have hp := (pow_pos h.pos n).le.trans (main_ge h)
    apply (short_window h hr ht).trans
    apply le_add_of_nonneg_of_le hp
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (add_nonneg (cost_nn n) zero_le_one)) (pow_pos h.pos _).le
  rw [show t = t-(n+1)+n+1 by omega]
  exact long_window h ha hw hr hs _

end Augment

open Augment Cap in
theorem leadingPolicy : Claim.leadingPolicy := by
  intro n hn
  exact ⟨total n,total_pos n,(eventually_large hn).mono fun _ h => leading h⟩

theorem augmented : Claim.augmented := by
  intro n hn
  obtain ⟨C,hC,he⟩ := leadingPolicy n hn
  exact ⟨C,hC,he.mono fun D h => ⟨capped n D,h⟩⟩

