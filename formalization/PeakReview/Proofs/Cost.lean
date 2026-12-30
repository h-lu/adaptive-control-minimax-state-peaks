module

public import PeakReview.Proofs.Rows

/-! The unrestricted minimax order, including infinite costs for individual policies. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ} {F G : Rows n} {x : Vec n} {K : Policy n} {A : Plant n}
  {w : Noise n} {T t : ℕ} {L : ℝ≥0∞}

theorem cost_le (h : ∀ A, fits F A → ∀ w : Noise n, legal w → ∀ t ≤ T,
    ENNReal.ofReal ‖state K A w x t‖ ≤ L) : cost F x K T ≤ L :=
  iSup_le fun A => iSup_le fun w => iSup_le fun t =>
    h A.1 A.2 w.1 w.2 t.val (Nat.le_of_lt_succ t.isLt)

theorem state_le_cost (ha : fits F A) (hw : legal w) (ht : t ≤ T) :
    ENNReal.ofReal ‖state K A w x t‖ ≤ cost F x K T :=
  le_iSup₂_of_le ⟨A,ha⟩ ⟨w,hw⟩ (le_iSup_of_le ⟨t,Nat.lt_succ_of_le ht⟩ le_rfl)

theorem allCost_le (h : ∀ A, fits F A → ∀ w : Noise n, legal w → ∀ t,
    ENNReal.ofReal ‖state K A w x t‖ ≤ L) : allCost F x K ≤ L :=
  iSup_le fun A => iSup_le fun w => iSup_le fun t => h A.1 A.2 w.1 w.2 t

theorem state_le_allCost (ha : fits F A) (hw : legal w) (t : ℕ) :
    ENNReal.ofReal ‖state K A w x t‖ ≤ allCost F x K :=
  le_iSup₂_of_le ⟨A,ha⟩ ⟨w,hw⟩ (le_iSup_of_le t le_rfl)

theorem cost_mono_rows (h : ∀ i, F i ⊆ G i) : cost F x K T ≤ cost G x K T :=
  cost_le fun A ha _ hw _ ht => state_le_cost (A := A) (fun i => h i (ha i)) hw ht

theorem allCost_mono_rows (h : ∀ i, F i ⊆ G i) : allCost F x K ≤ allCost G x K :=
  allCost_le fun A ha _ hw t => state_le_allCost (A := A) (fun i => h i (ha i)) hw t

theorem cost_mono (F : Rows n) (x : Vec n) (K : Policy n) : Monotone (cost F x K) :=
  fun _ _ h => cost_le fun _ ha _ hw _ ht => state_le_cost ha hw (ht.trans h)

theorem cost_le_all : cost F x K T ≤ allCost F x K :=
  cost_le fun _ ha _ hw t _ => state_le_allCost ha hw t

theorem allCost_eq (F : Rows n) (x : Vec n) (K : Policy n) :
    allCost F x K = ⨆ t, cost F x K t :=
  le_antisymm (allCost_le fun _ ha _ hw t =>
    le_iSup_of_le t (state_le_cost ha hw le_rfl)) (iSup_le fun _ => cost_le_all)

theorem value_mono (F : Rows n) (x : Vec n) : Monotone (value F x) :=
  fun _ _ h => iInf_mono fun K => cost_mono F x K h

theorem value_mono_rows (h : ∀ i, F i ⊆ G i) : value F x T ≤ value G x T :=
  iInf_mono fun _ => cost_mono_rows h

theorem gamma_mono (n : ℕ) : Monotone (gamma n) :=
  fun _ _ h => iInf_mono fun _ => allCost_mono_rows (fun _ _ ha j => (ha j).trans h)

theorem value_le_cost (K : Policy n) : value F x T ≤ cost F x K T := iInf_le _ K

theorem allValue_le_cost (K : Policy n) : allValue F x ≤ allCost F x K := iInf_le _ K

theorem value_le_all : value F x T ≤ allValue F x := iInf_mono fun _ => cost_le_all

theorem norm_le_cost (hp : populated F) : ENNReal.ofReal ‖x‖ ≤ cost F x K T := by
  obtain ⟨A, ha⟩ := exists_fits hp
  simpa only [state_zero] using state_le_cost (x := x) (K := K) ha (legal_zero n) (Nat.zero_le T)

theorem norm_le_value (hp : populated F) : ENNReal.ofReal ‖x‖ ≤ value F x T :=
  le_iInf fun _ => norm_le_cost hp

theorem norm_le_allValue (hp : populated F) : ENNReal.ofReal ‖x‖ ≤ allValue F x :=
  (norm_le_value (x := x) (T := 0) hp).trans value_le_all

theorem cost_zero (hp : populated F) : cost F x K 0 = ENNReal.ofReal ‖x‖ := by
  refine le_antisymm (cost_le ?_) (norm_le_cost hp)
  intro A ha w hw t ht
  rw [Nat.eq_zero_of_le_zero ht, state_zero]

theorem value_zero (hp : populated F) : value F x 0 = ENNReal.ofReal ‖x‖ :=
  le_antisymm ((value_le_cost (fun _ => 0)).trans_eq (cost_zero hp)) (norm_le_value hp)

theorem peak_le {L : ℝ} (h : ∀ A, fits (prior n D) A → ∀ w : Noise n, legal w →
    ∀ t, ‖state K A w 0 t‖ ≤ L) : peak D K ≤ ENNReal.ofReal L :=
  allCost_le fun A ha w hw t => ENNReal.ofReal_le_ofReal (h A ha w hw t)

theorem first_step (K : Policy n) (A : Plant n) (w : Noise n) :
    state K A w 0 1 = K [0] + w 0 := by
  rw [state_succ, state_zero, mulVec_zero, zero_add, path]

theorem norm_attained (hn : 1 ≤ n) (x : Vec n) : ∃ i, |x i| = ‖x‖ := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => |x j|)
    ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  exact ⟨i, le_antisymm (abs_coord _ _) ((norm_iff (abs_nonneg _)).mpr
    (fun j => hi j (Finset.mem_univ _)))⟩

def outwardUnit (x : ℝ) : ℝ := if x < 0 then -1 else 1

@[simp] theorem outward_abs (a : ℝ) : |outwardUnit a| = 1 := by
  unfold outwardUnit
  split <;> norm_num

theorem outward_mul (a : ℝ) : outwardUnit a * a = |a| := by
  unfold outwardUnit
  split
  · rw [abs_of_neg ‹_›, neg_one_mul]
  · rw [abs_of_nonneg (le_of_not_gt ‹_›), one_mul]

theorem outward_add (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    |a + outwardUnit a * b| = |a| + b := by
  unfold outwardUnit
  split
  · rw [abs_of_neg (by nlinarith : a + -1*b < 0), abs_of_neg ‹a < 0›]; ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ a + 1*b), abs_of_nonneg (le_of_not_gt ‹_›), one_mul]

def outer (x : Vec n) : Vec n := fun i => outwardUnit (x i)
theorem outer_le (x : Vec n) : ‖outer x‖ ≤ 1 := by
  rw [norm_iff zero_le_one]
  simp [outer]

theorem outer_add (x : Vec n) (i : Fin n) : |(x + outer x) i| = |x i| + 1 := by
  simpa [outer] using outward_add (x i) zero_le_one

theorem one_lower (hn : 1 ≤ n) (hD : 0 ≤ D) (K : Policy n) :
    ENNReal.ofReal (‖K [0]‖ + 1) ≤ through D K 1 := by
  let w : Noise n := fun _ => outer (K [0])
  obtain ⟨i, hi⟩ := norm_attained hn (K [0])
  refine le_trans ?_ (state_le_cost (K := K) (x := 0) (w := w)
    (fits_zero n hD) (fun _ => outer_le _) (le_refl 1))
  rw [first_step]
  apply ENNReal.ofReal_le_ofReal
  rw [← hi, ← outer_add]
  exact abs_coord _ _

theorem V_one (hn : 1 ≤ n) (hD : 0 ≤ D) : V n 1 D = 1 := by
  apply le_antisymm
  · refine le_trans (value_le_cost (fun _ => 0)) (cost_le ?_)
    intro A _ w hw t ht
    interval_cases t
    · simp
    · rw [first_step, zero_add]
      simpa using ENNReal.ofReal_le_ofReal (hw 0)
  · apply le_iInf
    intro K
    exact (ENNReal.one_le_ofReal.mpr (by linarith [norm_nonneg (K [0])])).trans
      (one_lower hn hD K)

theorem one_gamma (hn : 1 ≤ n) (hD : 0 ≤ D) : 1 ≤ gamma n D :=
  (V_one hn hD).symm.le.trans value_le_all

theorem cost_zero_radius (hn : 1 ≤ n) :
    gamma n 0 = 1 ∧ peak 0 (fun _ : List (Vec n) => 0) = 1 := by
  have hg := one_gamma hn (le_refl (0 : ℝ))
  let K : Policy n := fun _ => 0
  have hup : peak 0 K ≤ 1 := by
    apply allCost_le
    intro A ha w hw t
    have hz : A = 0 := by
      ext i j
      exact abs_nonpos_iff.mp (ha i j)
    subst A
    cases t with
    | zero => simp
    | succ t =>
      rw [state_succ, zero_mulVec, zero_add]
      simpa [K] using ENNReal.ofReal_le_ofReal (hw t)
  have hb : gamma n 0 ≤ peak 0 K := allValue_le_cost _
  exact ⟨le_antisymm (hb.trans hup) hg, le_antisymm hup (hg.trans hb)⟩


/-- Choose the entire matrix after specifying the outward first state.
The same choice produces both states, regardless of the second command. -/
theorem two_attack (hn : 1 ≤ n) (hD : 0 ≤ D) (K : Policy n) :
    ∃ (A : Plant n) (w : Noise n), fits (prior n D) A ∧ legal w ∧
      1 + n * D ≤ ‖state K A w 0 2‖ := by
  let x := K [0] + outer (K [0])
  let u := K [0,x]
  let A : Plant n := Matrix.of fun i j => outwardUnit (u i) * D * outwardUnit (x j)
  let w : Noise n := fun t => if t = 0 then outer (K [0]) else outer u
  have ha : fits (prior n D) A := by
    intro i j
    simp [A, abs_mul, abs_of_nonneg hD]
  have hw : legal w := by
    intro t
    dsimp [w]
    split <;> exact outer_le _
  have hx : state K A w 0 1 = x := by rw [first_step]; rfl
  have hu : K (path K A w 0 1) = u := by
    rw [path_succ, hx, path]; rfl
  have hs : (n : ℝ) ≤ ∑ j, |x j| := by
    have hh : ∀ j : Fin n, 1 ≤ |x j| := by
      intro j
      dsimp only [x]
      rw [outer_add]
      linarith [abs_nonneg (K [0] j)]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  let i : Fin n := ⟨0,hn⟩
  have hy : (A *ᵥ x) i = outwardUnit (u i) * D * ∑ j, |x j| := by
    change ∑ j, outwardUnit (u i) * D * outwardUnit (x j) * x j = _
    simp_rw [mul_assoc (outwardUnit (u i) * D), outward_mul]
    rw [Finset.mul_sum]
  refine ⟨A, w, ha, hw, ?_⟩
  rw [state_succ, hx, hu]
  apply le_trans _ (abs_coord _ i)
  rw [Pi.add_apply, Pi.add_apply, hy]
  have hb : 0 ≤ D * (∑ j, |x j|) + 1 := by positivity
  rw [show outwardUnit (u i) * D * (∑ j, |x j|) + u i + w 1 i =
      u i + outwardUnit (u i) * (D * (∑ j, |x j|) + 1) by
        change _ + outwardUnit (u i) = _; ring, outward_add _ hb]
  nlinarith [abs_nonneg (u i)]

theorem two_lower (hn : 1 ≤ n) (hD : 0 ≤ D) :
    ENNReal.ofReal (1 + n * D) ≤ V n 2 D := by
  apply le_iInf
  intro K
  obtain ⟨A, w, ha, hw, he⟩ := two_attack hn hD K
  exact (ENNReal.ofReal_le_ofReal he).trans (state_le_cost ha hw le_rfl)

theorem gamma_lower (hn : 1 ≤ n) (hD : 0 ≤ D) :
    ENNReal.ofReal (1 + n * D) ≤ gamma n D :=
  (two_lower hn hD).trans value_le_all

