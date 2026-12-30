module

public import PeakReview.Proofs.TripleBoost
public import PeakReview.Proofs.ThreeSlack

/-! Clipping the first three row evaluations by one before taking the next section. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Triple

variable {e H J : ℝ} {d p y w : Vec 3}

theorem front_high (q : ℝ) (s u : Vec 4) (a : ℝ) :
    front3 (high q s u 3 a) = front3 u := by
  ext i
  exact high_other (Fin.castSucc_ne_last i) _ _ _ _

theorem high_lower (q : ℝ) (s u : Vec 4) (e : ℝ) (ht : 0 ≤ total s+q) :
    total s + q ≤ |ray e ⬝ᵥ high q s u 3 (outwardUnit (ray e ⬝ᵥ u))| := by
  rw [high_dot,show ray e 3 = 1 from rfl,mul_one,outward_add _ ht]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem clip_to_two (y : Vec 3) (h : ∀ i j, |y i-y j| ≤ 6) :
    ∃ μ : ℝ, ∃ w ∈ box 3 1, ∀ i, |y i+w i-μ| ≤ 2 := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image y Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image y Finset.univ_nonempty
  let μ := (y i+y j)/2
  have he (l) : |μ-y l| ≤ 1+2 := by
    rw [abs_le]
    unfold μ
    constructor <;> linarith [hi l (Finset.mem_univ _),hj l (Finset.mem_univ _),
      (abs_le.mp (h i j)).2]
  choose w hw hw' using fun l => trim_radius (he l) zero_le_one (by norm_num)
  refine ⟨μ,w,hw,?_⟩
  intro l
  rw [show y l+w l-μ = w l-(μ-y l) by ring]
  exact hw' l

theorem equal_near (ha : 3 < a) (h : Small (equal a) u) :
    ∃ μ : ℝ, ∃ w ∈ box 3 1, ∀ i, |front3 (u+embed w) i-μ| ≤ 2 := by
  have ha' : 0 < a := by linarith
  have hmax (i : Fin 3) : equal a i.castSucc = ‖equal a‖ := by
    refine le_antisymm ((le_abs_self _).trans (abs_coord _ _)) ?_
    have hi : equal a i.castSucc = a := by fin_cases i <;> rfl
    rw [hi,norm_iff ha'.le]
    intro k
    fin_cases k <;> simp [equal,abs_of_pos ha'];linarith
  have he (i j : Fin 3) : |front3 u i-front3 u j| ≤ 6 := by
    have h' := h _ (hmax j) i.castSucc
    have ha'' (k : Fin 3) : equal a k.castSucc = a := by fin_cases k <;> rfl
    rw [res,ha'',ha'',mul_div_cancel₀ _ ha'.ne',equal_total] at h'
    unfold front3
    linarith
  obtain ⟨μ,w,hw,hr⟩ := clip_to_two _ he
  exact ⟨μ,w,hw,fun i => by simpa [front3] using hr i⟩

theorem equal_bound (ha : 3 < a) {μ : ℝ} (hy : ∀ i, |y i - μ| ≤ 2)
    (hp : p ∈ central (equal a) (7/9)) :
    |p ⬝ᵥ y| ≤ 28/9 := by
  have he := hp.2
  rw [equal_front,dotProduct_smul,smul_eq_mul] at he
  have h1 : p ⬝ᵥ (1 : Vec 3) = 0 :=
    (mul_eq_zero.mp he).resolve_left (by linarith)
  have h' := h1
  rw [dotProduct_comm,dot_one,Fin.sum_univ_three] at h'
  have hsum : ∑ i, |p i| ≤ 2*(7/9) := by
    rw [Fin.sum_univ_three]
    exact Three.triple_abs (hp.1 0) (hp.1 1) (hp.1 2) h'
  rw [show p ⬝ᵥ y = p ⬝ᵥ (y-μ • (1 : Vec 3)) by rw [dotProduct_sub,dotProduct_smul,h1,
    smul_zero,sub_zero],dotProduct]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (show (∑ i, |p i|)*2 ≤ 28/9 by linarith)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
  exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)


theorem equal_force (hq : 0 < q) (ha : 3 < a) :
    force q (target q) 3 q (prior 4 1) (equal a) := by
  intro u
  have ha' : 0 < a := by linarith
  apply use_small hq (by intro i;fin_cases i <;> simp [equal,ha'])
  intro h
  obtain ⟨μ,w,hw,hμ⟩ := equal_near ha h
  let e := 1/(3*a)
  have he : 0 < e := by unfold e;positivity
  have heu : e ≤ 1/9 := by unfold e;field_simp;linarith
  let σ := outwardUnit (ray e ⬝ᵥ (u+embed w))
  have hδ (i : Fin 4) : 7/9+(|embed w i|+1)*e ≤ 1 := by
    have hu : |embed w i| ≤ 1 := by
      cases i using Fin.lastCases with
      | last => exact abs_zero.le.trans zero_le_one
      | cast j => rw [embed_cast];exact hw j
    nlinarith
  have he' : e*(equal a 0+equal a 1+equal a 2) = 1 := by
    change e*(a+a+a) = 1
    unfold e;field_simp;ring
  apply transverse (b := 7/9) (δ := embed w) hq rfl he.le he' rfl hδ
    (show |σ| = 1 from outward_abs _)
  let z := high q (equal a) (u+embed w) 3 σ
  have hl : 10+q ≤ |ray e ⬝ᵥ z| :=
    le_trans (by rw [equal_total];linarith)
      (high_lower q (equal a) (u+embed w) e (by rw [equal_total];linarith))
  refine project_step (J := 28/9) (H := 62/9+q+q*q) hq (by change 0 < |ray e ⬝ᵥ z|;linarith)
    ?_ (by change 28/9 ≤ |ray e ⬝ᵥ z|;linarith)
    (by change _ ≤ |ray e ⬝ᵥ z| - _ + _;linarith) ?_
  · intro p hp
    rw [front_high]
    exact equal_bound ha hμ hp
  exact choose_equal he.le (by positivity) (by nlinarith) a z

