module

public import PeakReview.Proofs.LossRows
public import PeakReview.Proofs.PassiveUpper

/-! The limiting four-state family with one plant and an exact replay of the prescribed prefix. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Loss

variable {ε : ℝ}

def history (D ε : ℝ) : List Point := [0,first ε,second D ε,third D ε]
def after (D ε : ℝ) :=
  rowsAt (prior 2 D) (functional 2 D) (history D ε)

theorem small.update (he : small D ε) (hD : 0 < D) :
    after D ε = StatePeaks.update (rows D ε) (second D ε) ![-1+2*D^2*ε,1+2*D-2*D^2*ε] := by
  have hf := second_rows D (K := functional 2 D) (x := first ε)
    (by rw [functional_zero _ hD.le,sub_zero];exact he.unit) (second D ε)
  rw [functional_first hD.le he.unit,zero_add] at hf
  change rowsAt _ _ _ = rows D ε at hf
  have hk : functional 2 D [0,first ε,second D ε] = ![-D+2*D^2*ε,0] := by
    rw [functional_eq (by rw [hf];exact he.pop hD),hf]
    exact he.center hD
  rw [after,show history D ε = [0,first ε,second D ε] ++ [third D ε] from rfl,
    rows_snoc _ _ (by simp),hf,hk,show third D ε - ![-D+2*D^2*ε,0] =
      ![-1+2*D^2*ε,1+2*D-2*D^2*ε] by ext i;fin_cases i <;> simp [third];ring]
  rfl

theorem small.survive (he : small D ε) (hD : 0 < D) :
    populated (after D ε) ∧ line D ∈ halfDiff (after D ε 0) := by
  rw [he.update hD]
  obtain ⟨hp,hm,_,ht,_⟩ := he.members hD
  have hb := (he.bounds hD).2.2
  have hc := mul_pos (pow_pos hD 2) he.1
  refine ⟨?_,Lower.half_symm ⟨hp,?_⟩ ⟨hm,?_⟩⟩
  · intro i
    fin_cases i
    · exact ⟨_,hp,by simp [dotProduct,Fin.sum_univ_two,line,second,abs_le];constructor <;> linarith⟩
    exact ⟨_,ht,by simp [dotProduct,Fin.sum_univ_two,top,second,abs_le];constructor <;> linarith⟩
  all_goals simp [dotProduct,Fin.sum_univ_two,line,second,abs_le];constructor <;> linarith

theorem lower (hD : 0 < D) (he : small D ε) :
    ∃ (A : Plant 2) (w : Noise 2), fits (prior 2 D) A ∧ legal w ∧
      (let x := state (functional 2 D) A w 0
       x 1 = first ε ∧ x 2 = second D ε ∧ x 3 = third D ε ∧
       passivePeak D-6*D^3*ε ≤ ‖x 4‖) := by
  let K := functional 2 D
  let l := history D ε
  obtain ⟨hf,hd⟩ := he.survive hD
  obtain ⟨a,ha,hb⟩ := Lower.choice_row hd (third D ε) (K l)
  obtain ⟨A,w,hA,hw,hl,hs⟩ := row_replay_path (D := D) (K := K) (h := l) rfl hf ha
  change path K A w 0 3 = [0,first ε,second D ε,third D ε] at hl
  have h₁ := (path_take K A w 0 3 (by decide : 1 ≤ 3)).symm
  have h₂ := (path_take K A w 0 3 (by decide : 2 ≤ 3)).symm
  rw [hl] at h₁ h₂
  refine ⟨A,w,hA,hw,?_,?_,?_,?_⟩
  · change lastState (path K A w 0 1) = _
    rw [h₁];rfl
  · change lastState (path K A w 0 2) = _
    rw [h₂];rfl
  · change lastState (path K A w 0 3) = _
    rw [hl];rfl
  apply le_trans _ hs
  change _ ≤ 1+|a ⬝ᵥ third D ε+K l 0|
  have ht : line D ⬝ᵥ third D ε = 1-passivePeak D+6*D^3*ε := by
    simp [passivePeak,line,third,dotProduct,Fin.sum_univ_two];ring
  linarith [neg_le_abs (line D ⬝ᵥ third D ε)]

end Loss

theorem passive : Claim.passive :=
  fun _ hD => ⟨fun _ _ _ h hs => Passive.upper hD h hs,fun _ he he' => Loss.lower hD ⟨he,he'⟩⟩

