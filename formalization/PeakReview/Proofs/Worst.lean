module

public import PeakReview.Proofs.Recovery
public import PeakReview.Proofs.Continuation
public import PeakReview.Proofs.Polynomial

/-! Attainment and continuity of the inner maximization in (7.1). -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ} {k : ℕ} {F : Rows n} {x u : Vec n}

/-- Sequential versions permit the domain of compact convex row products
to remain a predicate on the original factors. -/
def ValueCont (n : ℕ) (D : ℝ) (k : ℕ) : Prop :=
  ∀ {F : Rows n} {x : Vec n} {Fs : ℕ → Rows n} {xs : ℕ → Vec n},
    good D F → (∀ j, good D (Fs j)) → rowLimit Fs F → Tendsto xs atTop (𝓝 x) →
    Tendsto (fun j => value (Fs j) (xs j) k) atTop (𝓝 (value F x k))

def WorstCont (n : ℕ) (D : ℝ) (k : ℕ) : Prop :=
  ∀ {F : Rows n} {x u : Vec n} {Fs : ℕ → Rows n} {xs us : ℕ → Vec n},
    good D F → (∀ j, good D (Fs j)) → rowLimit Fs F → Tendsto xs atTop (𝓝 x) →
    Tendsto us atTop (𝓝 u) →
    Tendsto (fun j => worst k (Fs j) (xs j) (us j)) atTop (𝓝 (worst k F x u))

theorem value_finite (hn : 1 ≤ n) (hD : 0 ≤ D) (hf : good D F) (x : Vec n) (k : ℕ) :
    value F x k ≠ ⊤ := ne_top_of_le_ne_top (allValue_finite hn hD hf x) value_le_all

theorem worst_max (hD : 0 ≤ D) (hv : ValueCont n D k) (hf : good D F)
    (x u : Vec n) : ∃ y ∈ observations F x,
      worst k F x u = value (update F x y) (u+y) k := by
  let g : observations F x → ℝ≥0∞ := fun y => value (update F x y) (u+y.val) k
  have : Nonempty (observations F x) := (obs_ne (pop_of_good hf) x).to_subtype
  obtain ⟨z,_,hz,hm⟩ := exists_seq_tendsto_sSup (Set.range_nonempty g) (OrderTop.bddAbove _)
  choose ys he using hm
  obtain ⟨φ,y,G,hφ,hy,hy',hr,hg,hi⟩ := upper_cut hD hf (fun _ => hf) (rows_const _)
    tendsto_const_nhds (ys := fun j => (ys j).val) (xs := fun _ => x) (fun j => (ys j).property)
  have ht := hv hg (fun j => update_good hf (ys (φ j)).property) hr (hy.const_add u)
  have hu : worst k F x u ≤ value G (u+y) k :=
    le_of_tendsto_of_tendsto' (hz.comp hφ.tendsto_atTop) ht (fun j => (he (φ j)).symm.le)
  exact ⟨y,hy',le_antisymm (hu.trans (value_mono_rows hi)) (succ_le_worst hy')⟩

theorem worst_finite (hn : 1 ≤ n) (hD : 0 ≤ D) (hv : ValueCont n D k)
    (hf : good D F) (x u : Vec n) : worst k F x u ≠ ⊤ := by
  obtain ⟨y,hy,e⟩ := worst_max hD hv hf x u
  rw [e]
  exact value_finite hn hD (update_good hf hy) _ _

theorem worst_cont (hD : 0 ≤ D) (hv : ValueCont n D k) : WorstCont n D k := by
  intro F x u Fs xs us hf hs hr hx hu
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨y,hy,e⟩ := worst_max hD hv hf x u
    obtain ⟨ys,ht,hm,hp⟩ := lower_cut hD hf hs hr hx hy
    have hlim := hv (update_good hf hy) (fun j => update_good (hs j) (hm j)) hp (hu.add ht)
    exact ((tendsto_order.mp hlim).1 _ (ha.trans_eq e)).mono
      (fun j hj => hj.trans_le (succ_le_worst (hm j)))
  · intro a ha
    by_contra hc
    obtain ⟨φ,hφ,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hc)
    choose ys hm he using fun j => worst_max hD hv (hs (φ j)) (xs (φ j)) (us (φ j))
    obtain ⟨ψ,y,G,hψ,hy,hy',hp,hg,hi⟩ := upper_cut hD hf (fun j => hs (φ j))
      (rows_comp hr hφ) (hx.comp hφ) hm
    have ht := hv hg (fun j => update_good (hs _) (hm (ψ j))) hp
      (((hu.comp hφ).comp hψ.tendsto_atTop).add hy)
    have hle : a ≤ value G (u+y) k :=
      ge_of_tendsto' ht (fun j => (not_lt.mp (hbad (ψ j))).trans_eq (he (ψ j)))
    exact ha.not_ge (hle.trans ((value_mono_rows hi).trans (succ_le_worst hy')))

theorem continuous_action (hw : WorstCont n D k) (hf : good D F) (x : Vec n) :
    Continuous (worst k F x) := by
  apply continuous_iff_seqContinuous.mpr
  intro us u hu
  exact hw hf (fun _ => hf) (rows_const _) tendsto_const_nhds hu

theorem worst_mono (F : Rows n) (x u : Vec n) : Monotone (fun k => worst k F x u) :=
  fun _ _ h => iSup_mono fun _ => value_mono _ _ h

theorem action_bound (hf : good D F) {y : Vec n} (hy : y ∈ observations F x)
    {L : ℝ≥0∞} (hl : L ≠ ⊤) (h : worst k F x u ≤ L) : ‖u‖ ≤ L.toReal + ‖y‖ := by
  have hx : ENNReal.ofReal ‖u+y‖ ≤ L :=
    (norm_le_value (T := k) (pop_of_good (update_good hf hy))).trans
      ((succ_le_worst hy).trans h)
  have hb := (ENNReal.ofReal_le_iff_le_toReal hl).mp hx
  calc
    ‖u‖ = ‖u+y-y‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hb le_rfl)

theorem worst_min (hn : 1 ≤ n) (hD : 0 ≤ D) (hv : ValueCont n D k)
    (hf : good D F) (x : Vec n) : ∃ u, worst k F x u = ⨅ v, worst k F x v := by
  have hc := continuous_action (worst_cont hD hv) hf x
  let S := {u | worst k F x u ≤ worst k F x 0}
  obtain ⟨y,hy⟩ := obs_ne (pop_of_good hf) x
  have hs : IsCompact S := by
    apply (isCompact_closedBall 0 ((worst k F x 0).toReal + ‖y‖)).of_isClosed_subset
      (isClosed_le hc continuous_const)
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact action_bound hf hy (worst_finite hn hD hv hf x 0) hu
  obtain ⟨u,hu,hmin⟩ := hs.exists_isMinOn ⟨0,le_refl (worst k F x 0)⟩ hc.continuousOn
  refine ⟨u, le_antisymm (le_iInf ?_) (iInf_le _ _)⟩
  intro v
  rcases le_total (worst k F x v) (worst k F x 0) with h|h
  · exact hmin (show v ∈ S from h)
  exact le_trans hu h

