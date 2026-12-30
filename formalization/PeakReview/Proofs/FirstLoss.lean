module

public import PeakReview.Proofs.PickData

/-! Relate the midpoint of the selected interval to the two endpoint distances in the containing interval. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

theorem shift {S T : Set Point} (hne : S.Nonempty) (hc : IsCompact S)
    (ht : IsCompact T) (h : S ⊆ T) (V : Point) :
    |mid (evals S V)-mid (evals T V)|+rad (evals S V) ≤ rad (evals T V) := by
  have he : evals S V ⊆ evals T V := Set.image_mono h
  have h₁ := csInf_le (eval_compact ht V).bddBelow
    (he ((eval_compact hc V).sInf_mem (eval_ne hne V)))
  have h₂ := le_csSup (eval_compact ht V).bddAbove
    (he ((eval_compact hc V).sSup_mem (eval_ne hne V)))
  rw [←le_sub_iff_add_le,abs_le,rad,rad,mid,mid]
  constructor <;> linarith

theorem smaller (h : b.valid) :
    2*b.F ≤ 2*b.R b.i-b.distance-|b.d ⬝ᵥ b.V| := by
  have hp := h.1.2.1
  have hh := shift (hp b.i).1 (hp b.i).2.1 (full h.1 b.i).2.1 ((selection h.1).2.1 b.i) b.V
  have ha := Cuts.pair_dev hp h.2.1 b.V
  have ht := abs_sub_le (b.f ⬝ᵥ b.V) (mid (evals (single b.Z b.V b.i) b.V))
    (mid (evals (b.E b.i) b.V))
  rw [abs_sub_comm (mid _) (mid _)] at ht
  unfold dev at ha
  unfold SwitchPair.F SwitchPair.distance SwitchPair.R dev
  linarith only [hh,ha,ht]

theorem threshold (h : b.valid) (he : b.ν = 2) : 2+2*b.D < b.R b.i := by
  by_contra! hn
  rw [SwitchPair.ν,ite_eq_left ((selection h.1).2.2 b.i hn)] at he
  norm_num at he

theorem use_gap (h : b.valid) (hl : t ≤ b.distance) (hg : 0 ≤ b.gap t) : b.prediction := by
  unfold SwitchPair.prediction
  unfold SwitchPair.gap SwitchPair.ν at hg
  split at hg
  · next he =>
    have he' : b.F = |dev (single b.Z b.V) b.i b.f b.V| := by
      rw [SwitchPair.F,dev,he];rfl
    rw [he']
    unfold SwitchPair.distance at hl
    linarith only [hg,mul_le_mul_of_nonneg_left hl (abs_nonneg (b.d b.i))]
  have hh : t ≤ 2*b.R b.i-2*b.F-|b.d ⬝ᵥ b.V| := by linarith only [smaller h,hl]
  linarith only [hg,mul_le_mul_of_nonneg_left hh (abs_nonneg (b.d b.i))]

theorem firstLoss : Claim.firstLoss := by
  intro b h
  exact ⟨zero_lt_one.trans (z_bound h.1),threshold h,fun _ => use_gap h⟩

