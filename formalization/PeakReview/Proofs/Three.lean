module

public import PeakReview.Proofs.ThreeLarge

/-! Proposition 8.5 with all first inputs, including zero and the threshold D = 1. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Three

variable {q R : ℝ} {u : Vec 3}

theorem sorted (hq : 0 < q) (hu : Antitone u) (hp : ∀ i, 0 ≤ u i) :
    demand q (target q) 2 u := by
  have h01 : u 1 ≤ u 0 := hu (by decide : (0 : Fin 3) ≤ 1)
  have h12 : u 2 ≤ u 1 := hu (by decide : (1 : Fin 3) ≤ 2)
  rcases le_or_gt (u 0) 2 with h0|h0
  · refine ⟨1,signed_cover _ hp (fun i => (hu (Fin.zero_le i)).trans h0),?_⟩
    apply force_mono (fun _ => Set.Subset.rfl) _ (corner hq)
    unfold target
    linarith [min_le_left (8+2*q) (9+q),mul_pos hq hq]
  rcases le_or_gt (u 1) 2 with h1|h1
  · refine ⟨![u 0+1,1,1],?_,force_mono (fun _ => Set.Subset.rfl)
      (add_le_add_left (min_le_left _ _) _) (one_force hq (by linarith))⟩
    rw [norm_iff zero_le_one]
    intro i
    rw [Pi.sub_apply,abs_le]
    fin_cases i <;> norm_num <;> constructor <;> linarith [hp 1,hp 2]
  by_cases h : u 2 ≤ 2 ∧ u 0-u 1 ≤ 2
  · refine ⟨![u 1+1,u 1+1,1],?_,two_force hq (by linarith)⟩
    rw [norm_iff zero_le_one]
    intro i
    rw [Pi.sub_apply,abs_le]
    fin_cases i <;> norm_num <;> constructor <;> linarith [hp 2,h.1,h.2]
  refine ⟨u+1,?_,wide_force hq ?_ ?_ ?_ ?_⟩
  · rw [add_sub_cancel_left,norm_iff zero_le_one]
    exact ones_box _
  · intro i;rw [Pi.add_apply,Pi.one_apply];linarith [hp i]
  · rw [Pi.add_apply,Pi.one_apply];linarith
  · intro i;exact add_le_add_left (hu (Fin.zero_le i)) _
  rw [Fin.sum_univ_three]
  simp only [Pi.add_apply,Pi.one_apply]
  rcases not_and_or.mp h with h|h <;> linarith [hp 2]

theorem target_le {D : ℝ} (hD : 0 < D) :
    8*D^3+lowerExtra D*D^2+D ≤ D^(2+1) * target D⁻¹ := by
  have he : 8*D^3+lowerExtra D*D^2+D = D^(2+1)*(8+lowerExtra D*D⁻¹+D⁻¹*D⁻¹) := by
    norm_num
    field_simp
  rw [he,target]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_left
  unfold lowerExtra
  split
  · rename_i h
    have := inv_le_one_of_one_le₀ h
    exact le_min le_rfl (by linarith)
  exact le_min (by linarith [inv_pos.mpr hD]) (by linarith)

theorem lower (D : ℝ) (hD : 0 ≤ D) :
    ENNReal.ofReal (1+8*D^3+lowerExtra D*D^2+D) ≤ V 3 4 D ∧
    ∀ K : Policy 3, ‖K [0]‖ ≤ 2 →
      ENNReal.ofReal (1+8*D^3+4*D^2+2*D) ≤ through D K 4 := by
  rcases hD.eq_or_lt with hD|hD
  · subst D
    have h : 1 ≤ V 3 4 0 :=
      (V_one (by decide : 1 ≤ 3) le_rfl).symm.le.trans (value_mono _ _ (by decide : 1 ≤ 4))
    exact ⟨by simpa using h,fun K _ => by simpa [through] using h.trans (value_le_cost K)⟩
  refine ⟨le_iInf fun K => ?_,corner_cost hD⟩
  obtain ⟨x,hx,h⟩ := demand_sorted (K [0]) (fun _ hu hp _ => sorted (inv_pos.mpr hD) hu hp)
  exact (ENNReal.ofReal_le_ofReal (by linarith [target_le hD])).trans (force_cost hD K hx h)

