module

public import PeakReview.Proofs.LaterEvent
public import PeakReview.Proofs.BoxSound

/-! Consequences of scalar bounds, with a separate direct proof at radius zero. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D : ℝ} {x y z : Point} {i j : Fin 2} {K : Policy 2}

namespace Fire

open Store Coeff

variable {A : Plant 2} {w : Noise 2} {r u : Tape} {k l t : ℕ} {b : Bool}

theorem optimal (hD : 0 ≤ D) (h : peak D K ≤ ENNReal.ofReal (P D)) :
    peak D K = gamma 2 D ∧ peak D K = ENNReal.ofReal (P D) :=
  ⟨le_antisymm (h.trans (gamma_lb hD)) (allValue_le_cost K),
    le_antisymm h ((gamma_lb hD).trans (allValue_le_cost K))⟩

theorem fits_zero_eq {B : Rows 2} (hb : good 0 B) : B = prior 2 0 := by
  have hz : ∀ p ∈ box 2 0, p = 0 := fun p hp =>
    funext (fun i => abs_nonpos_iff.mp (hp i))
  funext i
  apply Set.Subset.antisymm (hb i).2.2.2
  intro p hp
  obtain ⟨q,hq⟩ := (hb i).1
  exact (show q = p from (hz _ ((hb i).2.2.2 hq)).trans (hz _ hp).symm) ▸ hq

theorem zero_cost (hk : ∀ A w, fits (prior 2 0) A → legal w → ∀ t, command K A w t = 0) :
    peak 0 K = ENNReal.ofReal (P 0) := by
  apply (optimal le_rfl ?_).2
  apply peak_le
  intro A ha w hw t
  have hz : A = 0 := by ext i j;exact abs_nonpos_iff.mp (ha i j)
  cases t with
  | zero => simp [P]
  | succ t =>
    rw [show state K A w 0 (t+1) = A *ᵥ state K A w 0 t + command K A w t + w t from
      state_succ ..,hk A w ha hw t,hz,zero_mulVec,zero_add,zero_add]
    simpa [P] using hw t

theorem zero_plain : peak 0 (coefficient 2 0) = ENNReal.ofReal (P 0) := by
  apply zero_cost
  intro A w ha hw t
  rw [show command (coefficient 2 0) A w t = _ from full_command ha hw t,
    fits_zero_eq (info_good le_rfl _ ha hw _),prior_coefficients le_rfl]

theorem zero_small : peak 0 (online 0 (smallStep 0)) = ENNReal.ofReal (P 0) := by
  apply zero_cost
  intro A w ha hw t
  change (atStep 0 (smallStep 0) A w t).u = 0
  cases t with
  | zero => rfl
  | succ t =>
    have hs := fits_zero_eq ((small_short 0).good ha hw (t+1))
    rw [saved,(small_short 0).files] at hs
    rw [next]
    funext i
    simp [smallStep,hs,onRows,prior_coefficients le_rfl,shift]

theorem initial_action (hD : 0 ≤ D) : corrected D [0] = 0 := by
  have hp : populated (rowsAt (prior 2 D) (corrected D) [0]) := by
    rw [rows_zero];exact pop_of_good (prior_good _ hD)
  funext i
  have hh := corrected_eq hp i
  have hn : ¬fires D [] 0 i := by
    intro he
    have hf : 3 ≤ |(0 : Point) (other i)| := he.2.1.2.2.1
    norm_num at hf
  change corrected D [0] i = _
  rw [hh]
  simp only [rows_zero,prior_coefficients hD]
  change (0 : Point) i - (if ¬already D [] ∧ fires D [] 0 i then _ else 0) = _
  simp [hn]

def verified (D : ℝ) (b : Bool) : Prop :=
  ∀ A w, fits (prior 2 D) A → legal w → control (makeTape D A w b false)

theorem upper_corrected (hD : 0 < D) (hd : D ≤ 4/3) (hc : verified D false) :
    peak D (corrected D) ≤ ENNReal.ofReal (P D) :=
  peak_le fun _ ha _ hw => (coupled hD hd ha hw false).norm (hc _ _ ha hw)

theorem upper_small (hD : 0 < D) (hd : D ≤ 4/3) (hc : verified D true) :
    peak D (online D (smallStep D)) ≤ ENNReal.ofReal (P D) :=
  peak_le fun _ ha _ hw => (coupled hD hd ha hw true).norm (hc _ _ ha hw)

theorem upper_plain (hD : 0 < D) (hd : D ≤ threshold) (hc : verified D false) :
    peak D (coefficient 2 D) ≤ ENNReal.ofReal (P D) := by
  have ht : D ≤ 4/3 := by linarith only [bracket.2,hd]
  exact peak_le fun _ ha _ hw => (coupled hD ht ha hw false).plain (hc _ _ ha hw) hd

