module

public import PeakReview.Proofs.ThirdGain
public import PeakReview.Proofs.CenterTools

/-! The functional midpoint policy attains the exact three-transition minimax value. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

variable {A : Plant 2} {w : Noise 2}

theorem first_two (hD : 0 ≤ D) (hw : legal w) (A : Plant 2) :
    let K := functional 2 D
    let X := state K A w 0
    X 1 = w 0 ∧ command K A w 1 = 0 ∧
    info D K A w 2 = update (prior 2 D) (X 1) (X 2) := by
  let K := functional 2 D
  have hz : K [0] = 0 := functional_zero _ hD
  have he : state K A w 0 1 = w 0 := by rw [first_step,hz,zero_add]
  have hp : path K A w 0 1 = [0,w 0] := by rw [path_succ,he,path];rfl
  have hc : command K A w 1 = 0 := by rw [command,hp];exact functional_first hD (hw 0)
  refine ⟨he,hc,?_⟩
  change info D K A w (1+1) = _
  rw [info_succ,hc,sub_zero,show info D K A w 1 = prior 2 D by
    rw [info,hp,first_rows (by rw [hz,sub_zero];exact hw 0)]]

theorem initial_three (hD : 0 ≤ D) (ha : fits (prior 2 D) A) (hw : legal w) (t : ℕ) (ht : t ≤ 3) :
    ‖state (functional 2 D) A w 0 t‖ ≤ P D := by
  let K := functional 2 D
  obtain ⟨he,_,hf⟩ := first_two hD hw A
  have hs : fits (info D K A w 2) A := fits_path K _ ha hw _
  have hp := pop_of_fits hs
  rw [hf] at hp
  obtain ⟨hb,hr⟩ := third_radius hD (by rw [he];exact hw 0) hp
  have h₁ : 1 ≤ P D := by unfold P; nlinarith
  have h₂ : 1+2*D ≤ P D := by unfold P; nlinarith
  interval_cases t
  · rw [state_zero,norm_zero];exact (P_pos hD).le
  · rw [he];exact (hw 0).trans h₁
  · exact hb.trans h₂
  rw [functional_step ha hw 2]
  apply predict_le (info_good hD K ha hw 2) hs (hw 2) (P_pos hD).le
  rw [hf]
  exact hr

theorem thirdState : Claim.thirdState := by
  intro D hD
  refine ⟨le_antisymm ?_ ((V_lb hD).trans (value_le_cost _)),fun _ _ hx hp => third_radius hD hx hp⟩
  exact cost_le fun A ha w hw t ht => ENNReal.ofReal_le_ofReal (initial_three hD ha hw t ht)

theorem V_eq (hD : 0 ≤ D) : V 2 3 D = ENNReal.ofReal (P D) :=
  le_antisymm ((value_le_cost _).trans (thirdState D hD).1.le) (V_lb hD)

