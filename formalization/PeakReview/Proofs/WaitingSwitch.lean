module

public import PeakReview.Proofs.FrameScale
public import PeakReview.Proofs.ThirdGain

/-! The incoming observation and size bounds at an undelayed switch. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s a b c R q : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Rebase

open Blocks Store

variable {ε v f g : Point} {F H : Rows 2} {S T : Set Point} {r : Run} {k l t m : ℕ}

theorem medium (hr : r.valid) (hm : r.large = false) : 4/3 ≤ r.D ∧ r.D ≤ 2 := by
  simpa [hm] using hr.1

theorem large (hr : r.valid) (hl : r.large = true) : 2 ≤ r.D := by simpa [hl] using hr.1

theorem wait_switch (hm : r.large = false) (hs : r.switch t) :
    (r.atTime (t-1)).phase = .waiting ∧ ¬waitTest r.D (r.Z t) (r.x t) := by
  refine ⟨medium_wait hm hs.2.1,?_⟩
  cases t
  · exact (Nat.lt_irrefl _ hs.1).elim
  obtain ⟨b,hb⟩ := switch_pick hs
  cases b
  · rcases (passes hb).2 with h|h
    · exact h.2
    exact (Bool.false_ne_true (hm.symm.trans h.1)).elim
  exact (Bool.false_ne_true (hm.symm.trans (passes hb).1)).elim

theorem force_switch (hl : r.large = true) (hs : r.switch (t+1))
    (hw : (r.atTime t).phase = .waiting) : mode r t = .pick true := by
  obtain ⟨b,hb⟩ := switch_pick hs
  cases b
  · rcases (passes hb).2 with h|h
    · exact (Bool.false_ne_true (h.1.symm.trans hl)).elim
    have := h.2.1
    rw [hw] at this;contradiction
  exact hb

theorem z_bound (r : Run) (t : ℕ) (hr : r.valid) : ‖r.Z t‖ = r.D*‖r.x (t-1)‖ := by
  rw [Run.Z,norm_smul,Real.norm_eq_abs,abs_of_pos (pos hr)]

theorem wait_true (hr : r.valid) (hw : (r.atTime (t-1)).phase = .waiting) (ht : 0 < t) :
    populated (single (r.Z t) (r.x t)) := by
  cases t with
  | zero => contradiction
  | succ t =>
    intro i
    have hu := (wait_eq (t := t) hw).1
    refine ⟨normRow r.D (r.A i),normalize (pos hr) (hr.2.1 i),?_⟩
    rw [Run.Z,eval_norm (pos hr)]
    have hs := true_strip hr t i
    rw [strip,hu,sub_zero] at hs
    exact hs

theorem obs_size (hs : populated (single z v)) : ‖v‖ ≤ 1+oneNorm z := by
  apply (norm_iff (by unfold oneNorm;positivity : 0 ≤ 1+oneNorm z)).mpr
  intro i
  obtain ⟨f,hf,hb⟩ := hs i
  rw [←sub_add_cancel (v i) (f ⬝ᵥ z)]
  exact (abs_add_le _ _).trans (add_le_add (by rw [abs_sub_comm];exact hb) (Gain.box_dot hf z))

theorem previous_le (hr : r.valid) (hm : r.large = false)
    (hw : (r.atTime t).phase = .waiting) : ‖r.x t‖ ≤ 3 := by
  have hb : before r t := .inl ⟨hm,hw⟩
  obtain ⟨z,g,hz⟩ := raw_exists hr hb
  rcases (hz.wait hm).1 with h|h|h
  · linarith [(qrange hr).2]
  · have hv : ‖r.x t‖ ≤ oneNorm (r.x t) := by
      rw [Gain.sum_abs _ (dominant _),Gain.max_abs]
      exact le_add_of_nonneg_right (abs_nonneg _)
    linarith
  have hs : populated (single z (r.x t)) :=
    fun i => ⟨_,hz.rows i _ (both_true hr t i)⟩
  linarith [(Gain.sum_le z),h.1,obs_size hs]

theorem medium_size (hr : r.valid) (hm : r.large = false) (hs : r.switch t) :
    ‖r.Z t‖ ≤ 6 := by
  rw [z_bound r t hr]
  exact (mul_le_mul (medium hr hm).2 (previous_le hr hm (wait_switch hm hs).1)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

