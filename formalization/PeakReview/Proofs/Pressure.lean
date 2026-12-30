module

public import PeakReview.Proofs.Grow
public import PeakReview.Proofs.OffCenter

/-! Backward adversarial choices with row sets, keeping a final pair in one posterior row. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower

variable {D R q r : ℝ} {F G : Rows n} {x u : Vec n} {t : ℕ}

def cut (F : Rows n) (x y : Vec n) (r : ℝ) : Rows n :=
  fun i => {p ∈ F i | |p ⬝ᵥ x - y i| ≤ r}

def separated (R : ℝ) (F : Rows n) (x : Vec n) :=
  populated F ∧ ∃ i, ∃ d ∈ halfDiff (F i), R ≤ |d ⬝ᵥ x|

/-- Each round quantifies the input before choosing the new state. The noise
radius starts at r and is multiplied by q on every transition. -/
def force (q R : ℝ) : ℕ → ℝ → Rows n → Vec n → Prop
  | 0, _, F, x => separated R F x
  | t+1, r, F, x => ∀ u : Vec n, ∃ z, force q R t (r*q) (cut F x (z-u) r) z

def reply (q R : ℝ) (t : ℕ) (r : ℝ) (F : Rows n) (x u : Vec n) :=
  ∃ z, force q R t (r*q) (cut F x (z-u) r) z

theorem half_mono {S T : Set (Vec n)} (hs : S ⊆ T) : halfDiff S ⊆ halfDiff T := by
  rintro d ⟨a,ha,b,hb,he⟩
  exact ⟨a,hs ha,b,hs hb,he⟩

theorem half_pair {p d : Vec n} {S : Set (Vec n)} (hp : p+d ∈ S) (hm : p-d ∈ S) :
    d ∈ halfDiff S := ⟨_,hp,_,hm,by module⟩

theorem half_symm {d : Vec n} {S : Set (Vec n)} (hp : d ∈ S) (hm : -d ∈ S) :
    d ∈ halfDiff S := ⟨_,hp,_,hm,by module⟩

theorem separated_mono {B : ℝ} (hs : ∀ i, G i ⊆ F i) (hb : B ≤ R)
    (h : separated R G x) : separated B F x := by
  obtain ⟨hp,i,d,hd,he⟩ := h
  exact ⟨fun i => (hp i).mono (hs i),i,d,half_mono (hs i) hd,hb.trans he⟩

theorem force_mono {B : ℝ} (hs : ∀ i, G i ⊆ F i) (hb : B ≤ R)
    (h : force q R t r G x) : force q B t r F x := by
  induction t generalizing G F r x with
  | zero => exact separated_mono hs hb h
  | succ t ih =>
    intro u
    obtain ⟨z,hz⟩ := h u
    exact ⟨z,ih (G := cut G x (z-u) r) (fun i _ ha => ⟨hs i ha.1,ha.2⟩) hz⟩

theorem reply_mono {B : ℝ} (hs : ∀ i, G i ⊆ F i) (hb : B ≤ R)
    (h : reply q R t r G x u) : reply q B t r F x u := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,force_mono (G := cut G x (z-u) r) (fun i _ ha => ⟨hs i ha.1,ha.2⟩) hb hz⟩

theorem two_cases {a b c : ℝ} (h : 2*c ≤ |a-b|) : c ≤ |a| ∨ c ≤ |b| := by
  by_contra! h'
  linarith [abs_sub a b]

theorem choice_row {i : Fin n} {d : Vec n} (h : d ∈ halfDiff (F i)) (x u : Vec n) :
    ∃ a ∈ F i, |d ⬝ᵥ x| ≤ |a ⬝ᵥ x + u i| := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  have he : 2 * |((1/2 : ℝ) • (a-b)) ⬝ᵥ x| ≤ |(a ⬝ᵥ x + u i) - (b ⬝ᵥ x + u i)| := by
    rw [add_sub_add_right_eq_sub,smul_dotProduct,sub_dotProduct,smul_eq_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  exact (two_cases he).elim (fun h => ⟨a,ha,h⟩) (fun h => ⟨b,hb,h⟩)

theorem separated_cost {K : Policy n} {h : List (Vec n)} (hx : h.head? = some 0)
    (hp : separated R (rowsAt (prior n D) K h) (lastState h)) :
    ENNReal.ofReal (1+R) ≤ through D K h.length := by
  obtain ⟨hf,i,d,hd,he⟩ := hp
  obtain ⟨a,ha,hb⟩ := choice_row hd (lastState h) (K h)
  obtain ⟨A,hA⟩ := exists_fits hf
  let B := A.updateRow i a
  have hB : fits (rowsAt (prior n D) K h) B := by
    intro j
    by_cases hji : j = i
    · subst j; rw [show B i = a from updateRow_self];exact ha
    rw [show B j = A j from updateRow_ne hji]
    exact hA j
  let y := B *ᵥ lastState h + K h
  let z := y + outer y
  have hn : h ≠ [] := by rintro rfl;contradiction
  have hB' : fits (rowsAt (prior n D) K (h ++ [z])) B := by
    rw [rows_snoc _ _ hn,fits_update]
    exact ⟨hB,by rw [show z - K h - B *ᵥ lastState h = outer y by dsimp [z,y];abel];exact outer_le _⟩
  obtain ⟨hB₀,w,hw,hh,_⟩ := fits_replay (x := 0) (by rw [List.head?_append_of_ne_nil _ hn,hx]) hB'
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at hh
  apply le_trans _ (state_le_cost (K := K) (x := 0) hB₀ hw (le_refl h.length))
  rw [state,hh,last_snoc]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (abs_coord _ i)
  rw [show |z i| = |y i| + 1 from outer_add y i]
  have hy : y i = a ⬝ᵥ lastState h + K h i := by
    change B i ⬝ᵥ _ + _ = _
    rw [show B i = a from updateRow_self]
  rw [hy,add_comm]
  exact add_le_add_left (he.trans hb) _

