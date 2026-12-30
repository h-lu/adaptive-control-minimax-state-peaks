module

public import PeakReview.Proofs.Replay
public import PeakReview.Proofs.Bellman

/-! All-time comparison using a finite optimum, a signed replay and the first successful test. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Replay

variable {D : ℝ} {K : Policy n} {A : Plant n} {w : Noise n} {L : ℝ≥0∞}

theorem read_path (K : Policy n) (A : Plant n) (w : Noise n) (x : Vec n) {j t : ℕ} (h : j ≤ t) :
    read (path K A w x t) j = state K A w x j := by
  unfold read
  rw [path_eq_segment, List.getElem?_eq_getElem (by simp [segment]; omega)]
  simp [segment]

theorem horizon_ge (n : ℕ) : n+1 ≤ horizon n := by
  unfold horizon
  nlinarith

structure Prefix (D : ℝ) (q : ℕ → Vec n) (L : ℝ≥0∞) : Prop where
  safe : ∀ j ≤ horizon n, ENNReal.ofReal ‖q j‖ ≤ L
  wait : ∀ t : ℕ, (t = 1 ∨ t = 2) → ∃ s, t < s ∧ s ≤ horizon n ∧ ready D q s

theorem Prefix.until {q : ℕ → Vec n} {l : List (Vec n)} {s : ℕ}
    (h : Prefix D q L) (he : ∀ j ≤ s, read l j = q j)
    {t : ℕ} (ht : t = 1 ∨ t = 2) (hw : ∀ i, t < i → i < s → ¬ready D (read l) i) :
    s ≤ horizon n := by
  obtain ⟨i,hi,hi',hr⟩ := h.wait t ht
  by_contra! hs
  exact hw i hi (hi'.trans_lt hs) ((ready_congr fun j hj => he j (hj.trans (hi'.trans hs.le))).mpr hr)

theorem final_le {m : LocalPlay n} {x : Vec n} (h : Valid D K A x m)
    (ha : fits (prior n D) A)
    (pre : ∀ (B : Plant n) (v : Noise n), fits (prior n D) B → legal v →
      Prefix D (state (scaled D K) B v 0) L)
    (post : ∀ (B : Plant n) (v : Noise n), fits (prior n D) B → legal v →
      let q := state (scaled D K) B v 0
      ∀ s, (∃ j < s, factor n / D ≤ ‖q j‖) → ready D q s →
      ∀ i, s < i → ENNReal.ofReal ‖state (switchAt D (scaled D K) s) B v 0 i‖ ≤ L) :
    ENNReal.ofReal ‖x‖ ≤ L := by
  obtain ⟨v,hv,he⟩ := h.real
  let B := conjugate m.signs A
  have hb : fits (prior n D) B := signed_fits h.signs ha
  let T := m.xs.length-1
  let q := state (scaled D K) B v 0
  have hp : Prefix D q L := pre B v hb hv
  have ht := h.test
  have hx (j) (hj : j ≤ T) : read m.xs j = state (localLaw D K m.switchTime) B v 0 j := by
    exact (congrArg (fun l => read l j) he.symm).trans (read_path _ _ _ _ hj)
  have hn : ‖state (localLaw D K m.switchTime) B v 0 T‖ = ‖x‖ :=
    (congrArg norm ((congrArg lastState he).trans h.last)).trans (signed_norm h.signs x)
  rw [← hn]
  cases hs : m.switchTime with
  | none =>
    rw [hs] at hx ht
    apply hp.safe
    simp only [phase] at ht
    split at ht
    · obtain ⟨t,ht,_,_,hw⟩ := ht
      exact hp.until (l := m.xs) hx ht (fun i hi hi' => hw i hi (by dsimp [T] at hi';omega))
    · have := ht.1
      unfold T horizon
      omega
  | some s =>
    rw [hs] at hx ht
    obtain ⟨hl,hr,t,h1,h2,h3,hw⟩ := ht
    have hst : s ≤ T := by unfold T;omega
    have hx' (j) (hj : j ≤ s) : read m.xs j = q j :=
      (hx _ (hj.trans hst)).trans (switch_state _ _ _ _ hj)
    rw [localLaw]
    rcases hst.eq_or_lt with e|e
    · rw [switch_state D (scaled D K) B v e.ge]
      exact hp.safe T (e ▸ hp.until hx' h1 hw)
    · exact post B v hb hv s ⟨t,h2,by rw [hx' t h2.le] at h3; exact h3⟩ ((ready_congr hx').mp hr) T e


end Replay

theorem horizon_lower (hn : 2 ≤ n) {D : ℝ} (hD : 0 ≤ D) :
    ENNReal.ofReal (D^n) ≤ V n (horizon n) D := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (pow_nonneg hD n) hn')).trans
    ((power_lower hn hD).trans (value_mono _ _ (Replay.horizon_ge n)))

theorem gamma_poly (hn : 1 ≤ n) {D : ℝ} (hD : 0 ≤ D) :
    gamma n D ≤ ENNReal.ofReal (poly n D) :=
  (allValue_le_cost _).trans (poly_peak hn hD (.inl rfl))

theorem extension : Claim.extension := by
  intro n hn
  have hn' : 1 ≤ n := by omega
  filter_upwards [waitingTime n hn, stop n hn, eventually_ge_atTop (factor n)] with D hw hs hd
  have hD := (factor_pos n).trans_le hd
  have hτ := (div_le_one hD).mpr hd
  intro K hk
  let L := ENNReal.ofReal (prefixScale D K) * V n (horizon n) D
  obtain ⟨hl,hu⟩ := scale_limits hD K
  have hlo : ENNReal.ofReal (D^n) ≤ L :=
    (horizon_lower hn hD.le).trans (le_mul_of_one_le_left (bot_le)
      (by simpa using ENNReal.ofReal_le_ofReal hl))
  have hup : L ≤ ENNReal.ofReal (2 * poly n D) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (show prefixScale D K ≤ 2 by linarith))
      (value_le_all.trans (gamma_poly hn' hD.le))
  have hcost : through D (scaled D K) (horizon n) ≤ L := by
    exact (scaled_cost hD K _).trans_eq (congrArg (_ * ·) hk)
  apply allCost_le
  intro A ha w hv t
  apply Replay.final_le (Replay.local_valid hD hτ K ha hv t) ha
  · intro B v hb hv'
    have hsafe (j) (hj : j ≤ horizon n) :
        ENNReal.ofReal ‖state (scaled D K) B v 0 j‖ ≤ L := (state_le_cost hb hv' hj).trans hcost
    have hpos := zero_le_one.trans (poly_ge n hD.le)
    exact ⟨hsafe,hw _ (fun j hj => (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((hsafe _ hj).trans hup))⟩
  · intro B v hb hv' q s hc hr i hi
    exact (ENNReal.ofReal_le_ofReal (hs _ _ _ hb hv' s hc hr i hi)).trans hlo

theorem horizonComparison : Claim.horizonComparison := by
  intro n hn
  obtain ⟨d,hd⟩ := eventually_atTop.1 (extension n hn)
  refine ⟨max d 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro D hD N ρ
  obtain ⟨hl,hu⟩ := max_le_iff.mp hD
  have hp := zero_lt_one.trans_le hu
  have hn' : 1 ≤ n := by omega
  have bound (K : Policy n) (hk : through D K N = V n N D) :
      gamma n D ≤ ENNReal.ofReal (prefixScale D K) * V n N D :=
    (allValue_le_cost _).trans (hd D hl K hk)
  refine ⟨value_le_all,?_,gamma_finite hn' hp.le,?_⟩
  · obtain ⟨K,hk⟩ := (finite_dp hn' hp.le N).2 _ (prior_good n hp.le) 0
    exact (bound K hk).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (scale_limits hp K).2) _)
  · rintro ⟨K,hk,ha⟩
    apply le_antisymm _ value_le_all
    change gamma n D ≤ V n N D
    simpa only [scale_stays (D := D) ha, ENNReal.ofReal_one, one_mul] using bound K hk

