module

public import PeakReview.Proofs.CutSupport
public import PeakReview.Proofs.Dominance

/-! The normalized switch hypotheses place both selected intervals in a nonempty one-observation interval. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

theorem selection (h : picked D Z V E) : selected D Z V E := by
  obtain ⟨_,hg,⟨_,_,rfl⟩|⟨_,hs⟩⟩ := h
  · exact ⟨hg,fun _ => Set.Subset.rfl,fun _ _ => rfl⟩
  exact hs

theorem full (h : picked D Z V E) : good 1 (single Z V) :=
  Cuts.single_good fun i => ((h.2.1 i).1).mono ((selection h).2.1 i)

theorem observed (h : picked D Z V E) (i : Fin 2) : |V i| ≤ 1+oneNorm Z := by
  obtain ⟨f,hf⟩ := (full h i).1
  rw [←sub_add_cancel (V i) (f ⬝ᵥ Z)]
  exact (abs_add_le ..).trans (add_le_add ((abs_sub_comm ..).le.trans hf.2) (Gain.box_dot hf.1 _))

theorem sum_both (h : picked D Z V E) : oneNorm V ≤ 2*(1+oneNorm Z) := by
  rw [oneNorm];linarith [observed h 0,observed h 1]

theorem lower_sum (h : picked D Z V E) (ht : 2+2*D < oneNorm V) :
    D < oneNorm Z ∧ D/2 < ‖Z‖ := by
  have hh := sum_both h
  constructor <;> linarith [Gain.sum_le Z]

theorem z_bound (h : picked D Z V E) : 1 < ‖Z‖ := by
  have hd := h.1
  rcases h.2.2 with ⟨hz,ht|⟨hz',_⟩,_⟩|⟨hz,_⟩
  · have := (lower_sum h ht).2
    linarith
  · linarith
  linarith

theorem delayed (h : picked D Z V E) (hz : Z (other (dominant Z)) = 0) : D ≤ ‖Z‖ := by
  have ha := Gain.mag_other Z
  rw [hz,abs_zero] at ha
  rcases h.2.2 with ⟨_,ht|⟨h₁,h₂,_⟩,_⟩|⟨hd,_⟩
  · linarith [(lower_sum h ht).1,Gain.width Z]
  · linarith
  exact hd

theorem all_pair (h : b.valid) : pairIn (single b.Z b.V b.i) b.f b.d :=
  Cuts.moved h.2.1 ((selection h.1).2.1 b.i)

theorem narrow_pair (h : b.valid) (j : Fin 2) : |b.f j| + |b.d j| ≤ 1 :=
  Cuts.pair_cap (all_pair h) (fun _ hp => hp.1) j

theorem strip (h : b.valid) : |b.f ⬝ᵥ b.Z-b.V b.i| + |b.d ⬝ᵥ b.Z| ≤ 1 :=
  Cuts.offset (all_pair h) fun _ hp => hp.2

theorem amb (h : b.valid) (i : Fin 2) : |b.d i| ≤ 1 :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (narrow_pair h i)

theorem projection (h : b.valid) : |b.d ⬝ᵥ b.Z| ≤ 1 :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (strip h)

