module

public import PeakReview.Proofs.Worst

/-! Bellman recursion and both finite extrema, including attainment by history laws. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ} {k : ℕ} {F : Rows n}

theorem best_limit (hn : 1 ≤ n) (hD : 0 ≤ D) (hv : ValueCont n D k)
    {Fs : ℕ → Rows n} {xs : ℕ → Vec n} {x : Vec n} (hf : good D F)
    (hs : ∀ j, good D (Fs j)) (hr : rowLimit Fs F) (hx : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun j => ⨅ u, worst k (Fs j) (xs j) u) atTop (𝓝 (⨅ u, worst k F x u)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_contra hc
    obtain ⟨φ,hφ,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hc)
    choose us he using fun j => worst_min hn hD hv (hs (φ j)) (xs (φ j))
    obtain ⟨C,hC⟩ := obs_uniform hD hs hx
    have hb (j) : ‖us j‖ ≤ a.toReal + C := by
      obtain ⟨y,hy⟩ := obs_ne (pop_of_good (hs (φ j))) (xs (φ j))
      have hu : worst k (Fs (φ j)) (xs (φ j)) (us j) ≤ a := (he j).le.trans (not_lt.mp (hbad j))
      exact (action_bound (hs _) hy (ne_top_of_lt ha) hu).trans (by gcongr; exact hC _ _ hy)
    obtain ⟨u,ψ,hψ,hu⟩ := norm_subseq hb
    have ht := hφ.comp hψ.tendsto_atTop
    have hl := worst_cont hD hv hf (fun j => hs (φ (ψ j))) (rows_comp hr ht) (hx.comp ht) hu
    have hu' : worst k F x u ≤ a := le_of_tendsto' hl
      (fun j => (he (ψ j)).le.trans (not_lt.mp (hbad (ψ j))))
    exact ha.not_ge ((iInf_le _ u).trans hu')
  · intro a ha
    obtain ⟨u,hu⟩ := worst_min hn hD hv hf x
    have ht := worst_cont hD hv hf hs hr hx (tendsto_const_nhds (x := u))
    exact ((tendsto_order.mp ht).2 a (hu.trans_lt ha)).mono
      (fun j hj => lt_of_le_of_lt (iInf_le _ u) hj)

def FiniteOpt (n : ℕ) (D : ℝ) (k : ℕ) : Prop :=
  ∀ F : Rows n, good D F → ∀ x : Vec n, ∃ K, cost F x K k = value F x k

def DP (n : ℕ) (D : ℝ) (k : ℕ) : Prop :=
  ∀ F : Rows n, good D F → ∀ x : Vec n,
    value F x (k+1) = max (ENNReal.ofReal ‖x‖) (⨅ u, worst k F x u)

theorem dp_step (hn : 1 ≤ n) (hD : 0 ≤ D) (hv : ValueCont n D k) (ho : FiniteOpt n D k) :
    DP n D k ∧ FiniteOpt n D (k+1) := by
  have h (F : Rows n) (hf : good D F) (x : Vec n) :
      value F x (k+1) = max (ENNReal.ofReal ‖x‖) (⨅ u, worst k F x u) ∧
        ∃ K, cost F x K (k+1) = value F x (k+1) := by
    obtain ⟨u,hu⟩ := worst_min hn hD hv hf x
    obtain ⟨K,_,hK⟩ := dp_upper F x u k (fun _ hy => ho _ (update_good hf hy) _)
    rw [hu] at hK
    have hl := dp_lower (pop_of_good hf) k x
    have hup : value F x (k+1) ≤ cost F x K (k+1) := value_le_cost _
    exact ⟨le_antisymm (hup.trans hK) hl, K, le_antisymm (hK.trans hl) hup⟩
  exact ⟨fun F hf x => (h F hf x).1, fun F hf x => (h F hf x).2⟩

theorem finite_dp (hn : 1 ≤ n) (hD : 0 ≤ D) (k : ℕ) :
    ValueCont n D k ∧ FiniteOpt n D k := by
  induction k with
  | zero =>
    constructor
    · intro F x Fs xs hf hs hr hx
      rw [value_zero (pop_of_good hf)]
      simp_rw [show ∀ j, value (Fs j) (xs j) 0 = ENNReal.ofReal ‖xs j‖ from
        fun j => value_zero (pop_of_good (hs j))]
      exact ENNReal.tendsto_ofReal hx.norm
    · intro F hf x
      exact ⟨fun _ => 0, (cost_zero (pop_of_good hf)).trans (value_zero (pop_of_good hf)).symm⟩
  | succ k ih =>
    obtain ⟨hd,ho⟩ := dp_step hn hD ih.1 ih.2
    refine ⟨?_,ho⟩
    intro F x Fs xs hf hs hr hx
    rw [hd _ hf]
    simp_rw [show ∀ j, value (Fs j) (xs j) (k+1) =
      max (ENNReal.ofReal ‖xs j‖) (⨅ u, worst k (Fs j) (xs j) u) from fun j => hd _ (hs j) _]
    exact (ENNReal.tendsto_ofReal hx.norm).max (best_limit hn hD ih.1 hf hs hr hx)

theorem bellman_eq (hn : 1 ≤ n) (hD : 0 ≤ D) (hf : good D F) (x : Vec n) (k : ℕ) :
    value F x (k+1) = max (ENNReal.ofReal ‖x‖) (⨅ u, worst k F x u) :=
  (dp_step hn hD (finite_dp hn hD k).1 (finite_dp hn hD k).2).1 _ hf x

theorem bellman : Claim.bellman := by
  intro n hn D hD F hf x
  refine ⟨obs_ne (pop_of_good hf) x, obs_compact hf x, fun _ => obs_iff,
    fun _ hy => update_good hf hy, value_zero (pop_of_good hf), ?_⟩
  intro k
  obtain ⟨hv,ho⟩ := finite_dp hn hD k
  exact ⟨bellman_eq hn hD hf x k, worst_min hn hD hv hf x,
    fun u => ⟨worst_finite hn hD hv hf x u, worst_max hD hv hf x u⟩,
    value_finite hn hD hf x k, ho F hf x⟩

theorem continuity : Claim.continuity := by
  intro n hn D hD F hf x u Fs xs us hs hr hx hu k
  have hv : ValueCont n D k := (finite_dp hn hD k).1
  exact ⟨(ENNReal.tendsto_toReal (value_finite hn hD hf x k)).comp (hv hf hs hr hx),
    (ENNReal.tendsto_toReal (worst_finite hn hD hv hf x u)).comp
      (worst_cont hD hv hf hs hr hx hu)⟩

