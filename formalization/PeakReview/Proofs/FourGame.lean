module

public import PeakReview.Proofs.Width
public import PeakReview.Proofs.MinorGain

/-! Translated coefficient sets and the normalized four-dimensional attack. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower

variable {D R q r : ℝ} {F G : Rows n} {x u : Vec n} {t : ℕ}

theorem translate_force (m : Fin n → Vec n)
    (hs : ∀ i, ∀ p ∈ G i, m i+p ∈ F i) (h : force q R t r G x) : force q R t r F x := by
  induction t generalizing F G r x with
  | zero =>
    obtain ⟨hf,i,d,⟨p,hp,b,hb,he⟩,hl⟩ : separated R G x := h
    refine ⟨?_,i,d,⟨_,hs i p hp,_,hs i b hb,by rw [add_sub_add_left_eq_sub,he]⟩,hl⟩
    intro j
    obtain ⟨p,hp⟩ := hf j
    exact ⟨_,hs j p hp⟩
  | succ t ih =>
    intro u
    let u' : Vec n := fun i => u i + m i ⬝ᵥ x
    obtain ⟨z,hz⟩ := h u'
    refine ⟨z,ih (G := cut G x (z-u') r) ?_ hz⟩
    rintro i p ⟨hp,hp'⟩
    refine ⟨hs i p hp,?_⟩
    rwa [add_dotProduct,show m i ⬝ᵥ x + p ⬝ᵥ x - (z-u) i = p ⬝ᵥ x - (z-u') i by
      simp only [Pi.sub_apply,u'];ring]

theorem box_scalar {p : Vec n} {a : ℝ} (hp : p ∈ box n 1) (ha : |a| ≤ 1) :
    a • p ∈ box n 1 := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (hp i)

theorem axis_box (i : Fin n) : axis i ∈ box n 1 := by
  intro j
  unfold axis
  split <;> norm_num

theorem dot_one (u : Vec n) : (1 : Vec n) ⬝ᵥ u = ∑ i, u i := by simp [dotProduct]

namespace Four

variable {s z : Vec 4} {i j k : Fin 4} {a : ℝ}

def total (s : Vec 4) := ∑ i, s i
def target (q : ℝ) := 16+q+q*q+q*q*q

def flat (s : Vec 4) := fiber (box 4 1) s 0
def deck (s : Vec 4) (k : Fin 4) : Rows 4 :=
  fun i => if i = k then {0} else flat s

def high (q : ℝ) (s u : Vec 4) (k : Fin 4) (a : ℝ) :=
  u + (a*(total s+q)) • axis k

def victory (q : ℝ) (s u : Vec 4) :=
  reply q (target q) 2 q (prior 4 1) s u

def middle (q : ℝ) (s z : Vec 4) (k : Fin 4) :=
  force q (target q) 2 (q*q) (deck s k) z

theorem high_self (q : ℝ) (s u : Vec 4) (k : Fin 4) (a : ℝ) :
    high q s u k a k = u k + a*(total s+q) := by simp [high,axis]
theorem high_other (h : i ≠ k) (q : ℝ) (s u : Vec 4) (a : ℝ) :
    high q s u k a i = u i := by simp [high,axis,h]

theorem high_dot (q : ℝ) (s u p : Vec 4) (k : Fin 4) (a : ℝ) :
    p ⬝ᵥ high q s u k a = p ⬝ᵥ u + a*(total s+q) * p k := by
  rw [high,dotProduct_add,dotProduct_smul,dot_axis,smul_eq_mul]

theorem high_win {u : Vec 4} (hq : 0 < q) (ha : |a| = 1)
    (h : middle q s (high q s u k a) k) : victory q s u := by
  let m := fun i => if i = k then a • (1 : Vec 4) else 0
  let y := (a*total s) • axis k
  let w := (a*q) • axis k
  refine use_response (y := y) (w := w) (z := high q s u k a) ?_ ?_
    (translate_force m ?_ h)
  · intro i
    rw [show w = (a*q) • axis k from rfl,Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,ha,one_mul,abs_of_pos hq]
    exact mul_le_of_le_one_right hq.le (axis_box _ _)
  · rw [high,add_assoc,show y+w=(a*(total s+q)) • axis k by rw [mul_add,add_smul]]
  intro i p hp
  by_cases hi : i = k
  · subst i
    have he : p=0 := by simpa [deck] using hp
    subst p
    simp [m,y,axis,exactRows,fiber,prior,smul_dotProduct,total,dot_one,
      box_scalar (ones_box 4) ha.le]
  simp [m,y,axis,exactRows,fiber,prior,hi]
  simpa [deck,hi,flat,fiber] using hp

theorem flat_neg {p : Vec 4} (hp : p ∈ flat s) : -p ∈ flat s :=
  ⟨neg_box hp.1,by rw [neg_dotProduct,hp.2,neg_zero]⟩

theorem flat_scale {p : Vec 4} (hp : p ∈ flat s) (ha : |a| ≤ 1) : a • p ∈ flat s :=
  ⟨box_scalar hp.1 ha,by rw [smul_dotProduct,hp.2,smul_zero]⟩

theorem flat_zero (s : Vec 4) : 0 ∈ flat s := ⟨zero_box _,zero_dotProduct _⟩

theorem deck_zero (s : Vec 4) (k i : Fin 4) : 0 ∈ deck s k i := by
  unfold deck
  split
  · rfl
  exact flat_zero _

