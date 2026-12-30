module

public import PeakReview.Proofs.Lex

/-! The all-time information-state game and its stationary selector (Theorem 7.1). -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ} {F : Rows n} {σ : Rows n → Vec n → Vec n}

theorem stationary_action (σ : Rows n → Vec n → Vec n) (F : Rows n) (h : List (Vec n)) :
    stationary σ F h = σ (rowsAt F (stationary σ F) h) (lastState h) :=
  compile n _ h

theorem invariant_cost (hs : ∀ G : Rows n, good D G → ∀ x : Vec n,
    ∀ y ∈ observations G x, supValue (update G x y) (σ G x + y) ≤ supValue G x)
    (hf : good D F) (x : Vec n) :
    allCost F x (stationary σ F) ≤ supValue F x := by
  apply allCost_le
  intro A ha w hw t
  let K := stationary σ F
  let h := path K A w x
  let z := state K A w x
  let G := fun t => rowsAt F K (h t)
  have hg (t) : good D (G t) := good_path K x hf ha hw t
  apply (norm_le_sup (pop_of_good (hg t)) (x := z t)).trans
  induction t with
  | zero =>
    change supValue (rowsAt F K [x]) x ≤ _
    rw [rows_singleton]
  | succ t ih =>
    let y := A *ᵥ z t + w t
    have hy : y ∈ observations (G t) (z t) :=
      obs_iff.mpr ⟨A,_,fits_path K x ha hw t,hw t,rfl⟩
    have he : z (t+1) = K (h t) + y := by
      dsimp only [z,h,y]
      rw [state_succ]; abel
    have hu : G (t+1) = update (G t) (z t) y := by
      dsimp only [G,h]
      rw [path_succ, rows_snoc _ _ (path_ne _ _ _ _ _), show state K A w x (t+1) =
        K (path K A w x t) + y from he, add_sub_cancel_left]
      rfl
    rw [hu,he,show K (h t) = σ (G t) (z t) from stationary_action σ F (h t)]
    exact (hs _ (hg t) _ y hy).trans ih

theorem stationary_opt (hn : 1 ≤ n) (hD : 0 ≤ D) :
    ∃ σ : Rows n → Vec n → Vec n, ∀ F : Rows n, good D F → ∀ x : Vec n,
      lexFirst (safeFirst F x (supValue F x).toReal) (σ F x) ∧
      allCost F x (stationary σ F) = supValue F x ∧
      ∀ y ∈ observations F x, supValue (update F x y) (σ F x + y) ≤ supValue F x := by
  obtain ⟨σ,hl⟩ := lex_policy hn hD
  have hs : ∀ G : Rows n, good D G → ∀ x : Vec n,
      ∀ y ∈ observations G x, supValue (update G x y) (σ G x + y) ≤ supValue G x :=
    fun G hg x _ hy => (successor_safe (hl G hg x).1 hy).trans_eq
      (ENNReal.ofReal_toReal (sup_finite hn hD hg x))
  exact ⟨σ,fun F hf x => ⟨hl F hf x,
    le_antisymm (invariant_cost hs hf x) (sup_le_all.trans (allValue_le_cost _)),
    hs F hf x⟩⟩

theorem sup_eq (hn : 1 ≤ n) (hD : 0 ≤ D) (hf : good D F) (x : Vec n) :
    supValue F x = allValue F x := by
  obtain ⟨σ,hs⟩ := stationary_opt hn hD
  exact le_antisymm sup_le_all ((allValue_le_cost _).trans_eq (hs F hf x).2.1)

theorem increase : Claim.increase := by
  intro n hn D hD F hf x
  have ht := tendsto_atTop_iSup (value_mono F x)
  have he : (⨆ k, value F x k) = allValue F x := sup_eq hn hD hf x
  rw [he] at ht
  exact ⟨value_mono F x,fun _ _ h _ => value_mono_rows h,allValue_finite hn hD hf x,he,
    (ENNReal.tendsto_toReal (allValue_finite hn hD hf x)).comp ht⟩

theorem actions : Claim.actions := by
  intro n hn D hD F hf x L hl
  have hL : supValue F x ≤ ENNReal.ofReal L :=
    sup_le_all.trans ((ENNReal.ofReal_toReal (allValue_finite hn hD hf x)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hl))
  refine ⟨Set.Subset.antisymm ?_ ?_,safe_compact hn hD hf hL⟩
  · rintro _ ⟨K,rfl,hK⟩
    exact mem_safe.mpr (fun k => (worst_le_cost_all _ _ _ k).trans hK)
  · intro u hu
    obtain ⟨σ,hσ⟩ := stationary_opt hn hD
    let R := fun y => stationary σ (update F x y)
    refine ⟨join u R,rfl,joined_all_le ((norm_le_sup (pop_of_good hf)).trans hL) ?_⟩
    intro y hy
    exact (hσ _ (update_good hf hy) _).2.1.le.trans (successor_safe hu hy)

theorem selector : Claim.selector := by
  intro n hn D hD
  obtain ⟨σ,hσ⟩ := stationary_opt hn hD
  refine ⟨σ,?_,?_⟩
  · intro F hf x
    rw [← sup_eq hn hD hf x]
    refine ⟨(hσ F hf x).1,(hσ F hf x).2.1,?_⟩
    intro y hy
    rw [← sup_eq hn hD (update_good hf hy)]
    exact (hσ F hf x).2.2 _ hy
  exact (hσ _ (prior_good n hD) 0).2.1.trans (sup_eq hn hD (prior_good n hD) _)

