module

public import PeakReview.Proofs.Ninth

/-! The deviation at time nine leaves the full plant prior feasible. Pick the plant before playing the entire path. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Nine

variable {D : ℝ} {A : Plant 2} {w : Noise 2} {t : ℕ} {K : Policy 2}

def agrees (D : ℝ) (K : Policy 2) :=
  ∀ h : List Point, 1 ≤ h.length → h.length ≤ 9 → K h = law D h

def ninth (D : ℝ) := zeros 8 ++ [P D • axis 0]

theorem prefix_zero (hh : agrees D K) (hw : ∀ i, i < 8 → w i = 0) (A : Plant 2) (ht : t ≤ 8) :
    path K A w 0 t = zeros t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [path,ih (by omega),zeros_last,mulVec_zero,hw _ (by omega),hh _ (by simp) (by simp;omega),
      before D _ (by rw [zeros_len];omega),complete_zero,add_zero,add_zero,zeros_succ]

theorem ninth_path (hh : agrees D K) (hw : ∀ i, i < 8 → w i = 0)
    (hw' : w 8 = axis 0) (A : Plant 2) : path K A w 0 9 = ninth D := by
  rw [path,prefix_zero hh hw A (le_refl 8),zeros_last,mulVec_zero,zero_add,hw',hh _ (by simp)
    (by simp),law,ite_eq_left rfl,ninth]
  rw [sub_smul,one_smul,sub_add_cancel]

theorem extension_bound (hD : 2 ≤ D) (hh : agrees D K) :
    ENNReal.ofReal (1+D*P D) ≤ through D K 10 := by
  have hd : 0 ≤ D := by linarith
  let u := K (ninth D)
  let A : Plant 2 := Matrix.of (fun i _ => outwardUnit (u i)*D)
  let w : Noise 2 := fun i => if i < 8 then 0 else if i = 8 then axis 0 else outer u
  have ha : fits (prior 2 D) A := by
    intro i j
    change |outwardUnit (u i)*D| ≤ D
    rw [abs_mul,outward_abs,one_mul,abs_of_nonneg hd]
  have hw : legal w := by
    intro i
    unfold w;split_ifs
    · simp
    · exact axis_le
    exact outer_le _
  have he := ninth_path (w := w) hh (fun i hi => ite_eq_left hi) (by simp [w]) A
  have hx : state K A w 0 9 = P D • axis 0 := by
    rw [state,he,ninth,last_snoc]
  have ht : 1+D*P D ≤ ‖state K A w 0 10‖ := by
    apply le_trans _ (abs_coord _ 0)
    rw [state_succ,hx,he]
    change _ ≤ |(A 0 ⬝ᵥ (P D • axis 0))+u 0+outwardUnit (u 0)|
    rw [dotProduct_smul,smul_eq_mul,dot_axis]
    change _ ≤ |P D*(outwardUnit (u 0)*D)+u 0+outwardUnit (u 0)|
    rw [show P D*(outwardUnit (u 0)*D)+u 0+outwardUnit (u 0) =
      u 0+outwardUnit (u 0)*(1+D*P D) by ring,
      outward_add _ (add_nonneg zero_le_one (mul_nonneg hd (P_pos hd).le))]
    exact le_add_of_nonneg_left (abs_nonneg _)
  exact (ENNReal.ofReal_le_ofReal ht).trans (state_le_cost ha hw (le_refl 10))

theorem nonextension (hc : ∀ D : ℝ, 2 ≤ D →
    peak D (completePolicy true D) = ENNReal.ofReal (P D)) : Claim.nonextension := by
  intro D hD
  have hd : 0 ≤ D := by linarith
  have hv : ENNReal.ofReal (P D) ≤ V 2 9 D :=
    (V_lb hd).trans (value_mono _ _ (by decide : 3 ≤ 9))
  have hg : gamma 2 D ≤ ENNReal.ofReal (P D) :=
    (allValue_le_cost (completePolicy true D)).trans_eq (hc D hD)
  have he : through D (law D) 9 ≤ ENNReal.ofReal (P D) := through_le (hc D hD) hD
  refine ⟨law D,at_zero _,le_antisymm (he.trans hv) (value_le_cost _),
    le_antisymm value_le_all (hg.trans hv),?_⟩
  intro K hh
  have hh' := extension_bound hD (K := K) hh
  refine ⟨hh',lt_of_le_of_lt hg (lt_of_lt_of_le ?_ (hh'.trans cost_le_all))⟩
  have hp := P_pos hd
  have hl : P D < 1+D*P D := by nlinarith
  exact (ENNReal.ofReal_lt_ofReal_iff (hp.trans hl)).mpr hl

