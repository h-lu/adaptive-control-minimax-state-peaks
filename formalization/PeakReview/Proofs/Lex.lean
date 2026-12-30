module

public import PeakReview.Proofs.Bellman

/-! Finite-coordinate lexicographic minimization and compactness of safe action sets. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {F : Rows n} {D L : ℝ} {u x : Vec n}

theorem compact_lex {S : Set (Vec n)} (hs : IsCompact S) (hne : S.Nonempty) :
    ∃ u, lexFirst S u := by
  have step (k : ℕ) (hk : k ≤ n) : ∃ u ∈ S,
      ∀ i : Fin n, i.val < k → ∀ v ∈ S, (∀ j, j < i → u j = v j) → u i ≤ v i := by
    induction k with
    | zero =>
      obtain ⟨a,ha⟩ := hne
      exact ⟨a,ha,fun i hi => False.elim (by omega)⟩
    | succ k ih =>
      obtain ⟨a,ha,hmin⟩ := ih (by omega)
      let l : Fin n := ⟨k,hk⟩
      let T := S ∩ ⋂ j : Fin n, ⋂ _ : j < l, {v : Vec n | a j = v j}
      have hT : IsCompact T := hs.inter_right (isClosed_iInter fun j =>
        isClosed_iInter fun _ => isClosed_eq continuous_const (continuous_apply j))
      have ha' : a ∈ T := ⟨ha,Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun _ => rfl⟩
      obtain ⟨u,hu,hmu⟩ := hT.exists_isMinOn ⟨a,ha'⟩ (continuous_apply l).continuousOn
      have he (j) (hj : j < l) : a j = u j := Set.mem_iInter.mp (Set.mem_iInter.mp hu.2 j) hj
      refine ⟨u,hu.1,?_⟩
      intro i hi v hv hv'
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
      · have h' : i = l := Fin.ext h
        subst i
        exact hmu (show v ∈ T from ⟨hv,Set.mem_iInter.mpr fun j =>
          Set.mem_iInter.mpr fun hj => (he j hj).trans (hv' j hj)⟩)
      · have h' : i < l := h
        rw [← he _ h']
        exact hmin i h v hv (fun j hj => (he j (hj.trans h')).trans (hv' j hj))
  obtain ⟨u,hu,hm⟩ := step n le_rfl
  refine ⟨u,hu,?_⟩
  intro v hv
  by_cases h : u = v
  · exact .inl h
  have hn : ∃ i, u i ≠ v i := Function.ne_iff.mp h
  let s := Finset.univ.filter fun i => u i ≠ v i
  have hne : s.Nonempty := by simpa [s, Finset.Nonempty] using hn
  let i := s.min' hne
  have he (j) (hj : j < i) : u j = v j := by
    by_contra hc
    exact hj.not_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))
  exact .inr ⟨i,lt_of_le_of_ne (hm i i.isLt v hv he)
    (Finset.mem_filter.mp (s.min'_mem hne)).2,he⟩

def supValue (F : Rows n) (x : Vec n) : ℝ≥0∞ := ⨆ k, value F x k

theorem sup_le_all : supValue F x ≤ allValue F x := iSup_le fun _ => value_le_all

theorem sup_finite (hn : 1 ≤ n) (hD : 0 ≤ D) (hf : good D F) (x : Vec n) :
    supValue F x ≠ ⊤ := ne_top_of_le_ne_top (allValue_finite hn hD hf x) sup_le_all

theorem norm_le_sup (hp : populated F) : ENNReal.ofReal ‖x‖ ≤ supValue F x :=
  le_iSup_of_le 0 (norm_le_value hp)

theorem mem_safe : u ∈ safeFirst F x L ↔ ∀ k, worst k F x u ≤ ENNReal.ofReal L :=
  Set.mem_iInter

theorem successor_safe (hs : u ∈ safeFirst F x L) {y : Vec n} (hy : y ∈ observations F x) :
    supValue (update F x y) (u+y) ≤ ENNReal.ofReal L :=
  iSup_le fun k => (succ_le_worst hy).trans (mem_safe.mp hs k)

theorem safe_compact (hn : 1 ≤ n) (hD : 0 ≤ D) (hf : good D F)
    (hL : supValue F x ≤ ENNReal.ofReal L) :
    (safeFirst F x L).Nonempty ∧ IsCompact (safeFirst F x L) := by
  let S := fun k => {u : Vec n | worst k F x u ≤ ENNReal.ofReal L}
  have hclosed (k : ℕ) : IsClosed (S k) :=
    isClosed_le (continuous_action (worst_cont hD (finite_dp hn hD k).1) hf x) continuous_const
  have hne (k) : (S k).Nonempty := by
    obtain ⟨u,hu⟩ := worst_min hn hD (finite_dp hn hD k).1 hf x
    refine ⟨u,?_⟩
    change worst k F x u ≤ ENNReal.ofReal L
    rw [hu]
    have hb : value F x (k+1) ≤ supValue F x := le_iSup _ _
    exact (le_max_right _ _).trans ((dp_lower (pop_of_good hf) k x).trans (hb.trans hL))
  have hsub (k) : S (k+1) ⊆ S k := fun u hu =>
    le_trans (worst_mono F x u (Nat.le_succ k)) hu
  obtain ⟨y,hy⟩ := obs_ne (pop_of_good hf) x
  have hc : IsCompact (S 0) := by
    apply (isCompact_closedBall 0 ((ENNReal.ofReal L).toReal + ‖y‖)).of_isClosed_subset (hclosed 0)
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact action_bound hf hy ENNReal.ofReal_ne_top hu
  exact ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hsub hne hc hclosed,
    hc.of_isClosed_subset (isClosed_iInter hclosed) (Set.iInter_subset S 0)⟩

theorem lex_policy (hn : 1 ≤ n) (hD : 0 ≤ D) :
    ∃ σ : Rows n → Vec n → Vec n, ∀ F : Rows n, good D F → ∀ x : Vec n,
      lexFirst (safeFirst F x (supValue F x).toReal) (σ F x) := by
  have h : ∀ F : Rows n, ∀ x : Vec n, good D F →
      ∃ u, lexFirst (safeFirst F x (supValue F x).toReal) u := by
    intro F x hf
    obtain ⟨hs,hc⟩ := safe_compact hn hD hf
      (ENNReal.ofReal_toReal (sup_finite hn hD hf x)).symm.le
    exact compact_lex hc hs
  choose! σ hσ using h
  exact ⟨σ,fun F hf x => hσ F x hf⟩

