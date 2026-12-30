module

public import PeakReview.Proofs.Selector

/-! Finite cells and preservation of every row of the actual posterior under disturbance slack. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Cells

variable {m : ℕ} {D L c : ℝ} {F : Rows n} {x y v : Vec n}

theorem cover_interval (hm : 1 ≤ m) {a b z : ℝ} (hz : a ≤ z) (hu : z ≤ a + m*b) :
    ∃ i : Fin m, a + i.val*b ≤ z ∧ z ≤ a + i.val*b + b := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hu
    rcases le_or_gt (a + m*b) z with h|h
    · exact ⟨Fin.last _,h,by rw [Fin.val_last];linarith⟩
    have hp : 1 ≤ m := by
      by_contra! h'
      rw [show m = 0 by omega] at h
      simp at h
      exact h.not_ge hz
    obtain ⟨i,hi,hi'⟩ := ih hp h.le
    exact ⟨i.castSucc,hi,hi'⟩

abbrev Cell (n m : ℕ) := Fin n → Fin m

theorem partition (n : ℕ) (hm : 1 ≤ m) (hL : 0 ≤ L) :
    ∃ f : Vec n → Cell n m, ∀ v x, ‖v‖ ≤ L → ‖x‖ ≤ L → f v = f x → ‖v-x‖ ≤ 2*L/m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  let b := 2*L/m
  have he : -L + m*b = L := by unfold b; field_simp; ring
  have h (z : ℝ) : ∃ i : Fin m, |z| ≤ L → -L + i.val*b ≤ z ∧ z ≤ -L + i.val*b + b := by
    by_cases hz : |z| ≤ L
    · obtain ⟨i,hi⟩ := cover_interval hm (abs_le.mp hz).1 ((abs_le.mp hz).2.trans_eq he.symm)
      exact ⟨i,fun _ => hi⟩
    exact ⟨⟨0,hm⟩,fun hz' => (hz hz').elim⟩
  choose g hg using h
  refine ⟨fun v j => g (v j),?_⟩
  intro v x hv hx hcell
  rw [norm_iff (by positivity)]
  intro j
  obtain ⟨hv1,hv2⟩ := hg (v j) ((abs_coord _ _).trans hv)
  obtain ⟨hx1,hx2⟩ := hg (x j) ((abs_coord _ _).trans hx)
  have hj : g (v j) = g (x j) := congrFun hcell j
  rw [hj] at hv1 hv2
  change |v j - x j| ≤ b
  rw [abs_le]; constructor <;> linarith

theorem card_le (S : Finset (Cell n m)) : S.card ≤ m^n := by
  simpa [Cell] using S.card_le_univ

theorem strip_slack (hD : 0 ≤ D) (hc : 0 ≤ c)
    (he : n*D*(2*L/m) + c ≤ 1) (hf : good D F) (hv : ‖v-c • x‖ ≤ 2*L/m) (y : Vec n) :
    ∀ i, update F x y i ⊆ update F v (c • y) i := by
  intro i a ha
  obtain ⟨ha,hb⟩ := ha
  have hnorm := (norm_iff hD).mpr ((hf i).2.2.2 ha)
  have hd : |a ⬝ᵥ (v - c • x)| ≤ n*D*(2*L/m) :=
    (dot_bound _ _).trans (by gcongr)
  refine ⟨ha,?_⟩
  rw [show a ⬝ᵥ v - (c • y) i = a ⬝ᵥ (v - c • x) + c * (a ⬝ᵥ x - y i) by
    rw [dotProduct_sub, dotProduct_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul];ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hc]
  exact (add_le_add hd (mul_le_of_le_one_right hc hb)).trans he


/-- Each previously visited cell has a virtual representative and enough remaining
depth to visit every other cell once and then take one more transition. -/
structure Safe (F : Rows n) (L c : ℝ) (f : Vec n → Cell n m) (x : Vec n)
    (S : Finset (Cell n m)) : Prop where
  bounded : ‖c • x‖ ≤ L
  visited : f (c • x) ∈ S
  reps : ∀ j ∈ S, ∃ v, f v = j ∧ value F v (m^n-S.card+1) ≤ ENNReal.ofReal L

variable {S : Finset (Cell n m)} {f : Vec n → Cell n m}

theorem Safe.next {G : Rows n} {x' : Vec n}
    (h : Safe F L c f x S) (hL : 0 ≤ L) (hg : populated G) (hs : ∀ i, G i ⊆ F i)
    (hb : value G (c • x') (m^n-S.card) ≤ ENNReal.ofReal L) :
    Safe G L c f x' (insert (f (c • x')) S) := by
  refine ⟨(ENNReal.ofReal_le_ofReal_iff hL).mp ((norm_le_value hg).trans hb),
    Finset.mem_insert_self _ _,?_⟩
  intro j hj
  by_cases hj' : j ∈ S
  · obtain ⟨v,hv,hu⟩ := h.reps j hj'
    refine ⟨v,hv,(value_mono_rows hs).trans ((value_mono F _ ?_).trans hu)⟩
    have := Finset.card_le_card (Finset.subset_insert (f (c • x')) S)
    omega
  · have hj'':= (Finset.mem_insert.mp hj).resolve_right hj'
    subst j
    refine ⟨c • x',rfl,?_⟩
    have hcard := card_le (insert (f (c • x')) S)
    rw [Finset.card_insert_of_notMem hj'] at hcard ⊢
    exact (value_mono _ _ (by omega : m^n-(S.card+1)+1 ≤ m^n-S.card)).trans hb

theorem finite_safe (hn : 1 ≤ n) (hD : 0 ≤ D) (hL : 0 ≤ L) (hc : 0 < c)
    (he : n*D*(2*L/m) + c ≤ 1)
    (hcell : ∀ v x, ‖v‖ ≤ L → ‖x‖ ≤ L → f v = f x → ‖v-x‖ ≤ 2*L/m)
    (k : ℕ) (hf : good D F) (h : Safe F L c f x S) :
    value F x k ≤ ENNReal.ofReal (L / c) := by
  have hx : ENNReal.ofReal ‖x‖ ≤ ENNReal.ofReal (L / c) := by
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hc,mul_comm]
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hc] using h.bounded
  induction k generalizing F x S with
  | zero => rwa [value_zero (pop_of_good hf)]
  | succ k ih =>
    obtain ⟨v,hv,hb⟩ := h.reps _ h.visited
    have hv' := (ENNReal.ofReal_le_ofReal_iff hL).mp ((norm_le_value (pop_of_good hf)).trans hb)
    have hδ := hcell v _ hv' h.bounded hv
    obtain ⟨a,ha⟩ := worst_min hn hD (finite_dp hn hD (m^n-S.card)).1 hf v
    rw [bellman_eq hn hD hf, ←ha] at hb
    rw [bellman_eq hn hD hf]
    refine max_le hx ((iInf_le _ (c⁻¹ • a)).trans (iSup_le ?_))
    rintro ⟨y,hy⟩
    have hu := strip_slack hD hc.le he hf hδ y
    have ho : c • y ∈ observations F v :=
      fun i => let ⟨z,hz⟩ := show (update F x y i).Nonempty from hy i
               ⟨z,hu i hz⟩
    have hz : value (update F x y) (c • (c⁻¹ • a + y)) (m^n-S.card) ≤ ENNReal.ofReal L := by
      rw [smul_add,smul_inv_smul₀ hc.ne']
      exact (value_mono_rows hu).trans ((succ_le_worst ho).trans (le_of_max_le_right hb))
    have h' := h.next (G := update F x y) (x' := c⁻¹ • a + y) hL hy (fun _ _ hz => hz.1) hz
    apply ih (update_good hf hy) h'
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hc).mpr (by
      rw [mul_comm]; simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hc] using
        h'.bounded))


theorem all_safe (hn : 1 ≤ n) (hD : 0 ≤ D) (hL : 0 ≤ L) (hc : 0 < c)
    (hm : 1 ≤ m) (he : n*D*(2*L/m) + c ≤ 1)
    (hb : V n (m^n) D ≤ ENNReal.ofReal L) : gamma n D ≤ ENNReal.ofReal (L/c) := by
  obtain ⟨f,hcell⟩ := partition n hm hL
  have h : Safe (prior n D) L c f 0 {f 0} := by
    refine ⟨by simpa using hL,by simp,?_⟩
    intro j hj
    have hp : 1 ≤ m^n := Nat.one_le_pow n m hm
    refine ⟨0,(Finset.mem_singleton.mp hj).symm,?_⟩
    rw [Finset.card_singleton,Nat.sub_add_cancel hp]
    exact hb
  rw [gamma,←sup_eq hn hD (prior_good n hD)]
  exact iSup_le fun k => finite_safe hn hD hL hc he hcell k (prior_good n hD) h

end Cells

theorem V_pos {T : ℕ} {D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) (ht : 1 ≤ T) :
    0 < (V n T D).toReal := by
  have h : 1 ≤ V n T D := (V_one hn hD).symm.le.trans (value_mono _ _ ht)
  have he : V n T D ≠ ⊤ := value_finite hn hD (prior_good n hD) _ _
  exact ENNReal.toReal_pos (zero_lt_one.trans_le h).ne' he

theorem reciprocals : Claim.reciprocals := by
  intro n hn D hD m T hm ht
  let L := (V n T D).toReal
  let r := 2*n*D/(m:ℝ)
  have hL : 0 < L := V_pos hn hD ((Nat.one_le_pow _ _ hm).trans ht)
  have hu : L ≤ (gamma n D).toReal := ENNReal.toReal_mono (gamma_finite hn hD) value_le_all
  refine ⟨?_,inv_anti₀ hL hu⟩
  change L⁻¹ - r ≤ _
  by_cases hs : L⁻¹ - r ≤ 0
  · exact hs.trans (inv_nonneg.mpr ENNReal.toReal_nonneg)
  let c := 1 - r*L
  have heq : c = (L⁻¹ - r) * L := by rw [sub_mul,inv_mul_cancel₀ hL.ne']
  have hc : 0 < c := heq.symm ▸ mul_pos (not_le.mp hs) hL
  have he : n*D*(2*L/m) + c ≤ 1 := by unfold c r; exact le_of_eq (by ring)
  have hb : V n (m^n) D ≤ ENNReal.ofReal L :=
    (value_mono _ _ ht).trans_eq
      (ENNReal.ofReal_toReal (value_finite hn hD (prior_good n hD) 0 T)).symm
  have hg := Cells.all_safe hn hD hL.le hc hm he hb
  have hg' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
  rw [ENNReal.toReal_ofReal (by positivity)] at hg'
  have hx : (L/c)⁻¹ = L⁻¹ - r := by rw [inv_div,heq,mul_div_cancel_right₀ _ hL.ne']
  rw [←hx]
  exact inv_anti₀ (hL.trans_le hu) hg'

