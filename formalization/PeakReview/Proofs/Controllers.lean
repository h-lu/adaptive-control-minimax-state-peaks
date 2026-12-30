module

public import PeakReview.Proofs.WholeRun
public import PeakReview.Proofs.ApplyFire
public import PeakReview.Proofs.RecordedPeak

/-! Discharge the controller and storage obligations from the true pointwise bounds, for all radii and both endpoints. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Blocks

open Store

variable {r : Run} {v z f p g : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool} {i j : Fin 2} {D : ℝ}

def regime (large : Bool) (D : ℝ) :=
  if large then 2 ≤ D else 4/3 ≤ D ∧ D ≤ 2

theorem regime.pos (hd : regime large D) : 0 < D := by
  unfold regime at hd;split at hd <;> linarith

theorem complete (hs : Claim.switchBounds) (hs' : Claim.largeSelection) : Claim.completeSwitch := by
  intro large D hD K
  change regime large D at hD
  refine ⟨rfl,(Fire.optimal hD.pos.le ?_).2,?_⟩
  · apply peak_le
    intro A ha w hw t
    exact run_bound hs hs' (r := ⟨large,false,D,A,w⟩) ⟨hD,ha,hw⟩ t
  intro A w ha hw t
  exact retained (r := ⟨large,false,D,A,w⟩) ⟨hD,ha,hw⟩ t

def works (D : ℝ) (m : Step) :=
  StatePeaks.retained D m ∧ peak D (online D m) = ENNReal.ofReal (P D)

theorem online_works (hs : Claim.switchBounds) (hs' : Claim.largeSelection)
    (hd : regime large D) : works D (onlineStep large D) := by
  refine ⟨?_,(Fire.optimal hd.pos.le ?_).2⟩
  · intro A w ha hw t
    exact retained (r := ⟨large,true,D,A,w⟩) ⟨hd,ha,hw⟩ t
  apply peak_le
  intro A ha w hw t
  exact run_bound hs hs' (r := ⟨large,true,D,A,w⟩) ⟨hd,ha,hw⟩ t

theorem branches (hc : Fire.cover) (hs : Claim.switchBounds) (hs' : Claim.largeSelection) :
    Claim.branches := by
  intro D hD _
  exact ⟨Fire.small_of_cover hc hD,fun hd => online_works hs hs' (large := false) hd,
    fun hd => online_works hs hs' (large := true) hd⟩

theorem store (hb : Claim.branches) : Claim.storage := by
  intro D hD K
  obtain ⟨hl,hm,hh⟩ := hb D hD
  have h : works D (boundedStep D) := by
    rw [boundedStep]
    split
    · next hd => exact hl hd
    split
    · next hd he => exact hm ⟨by linarith,he.le⟩
    next hd he => exact hh (le_of_not_gt he)
  have he : peak D K = ENNReal.ofReal (P D) := h.2
  refine ⟨rfl,h.1,le_antisymm ?_ (value_le_cost K),(Fire.optimal hD he.le).1,
    he,record_retained D,record_peak hD⟩
  rw [V_eq hD]
  exact cost_le_all.trans he.le

