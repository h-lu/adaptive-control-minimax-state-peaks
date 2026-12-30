module

public import PeakReview.Proofs.Cyclic

/-! A signed choice of three responses creates a projection gap of prescribed size. -/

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

theorem embed_smul (b : ℝ) (w : Vec 3) : embed (b • w) = b • embed w := by
  ext i;fin_cases i <;> simp [embed]

theorem front_embed (w : Vec 3) : front3 (embed w) = w := by ext i;exact embed_cast _ _

theorem boost (u : Vec 4) (p w : Vec 3) (hw : w ∈ box 3 1) (hH : 0 ≤ H)
    (hp : a ≤ p ⬝ᵥ w - (p ⬝ᵥ front3 z)/(ray e ⬝ᵥ z) * (ray e ⬝ᵥ embed w))
    (ha : 0 ≤ a) :
    ∃ w' ∈ box 3 H, a * H ≤ |p ⬝ᵥ hat e z (u+embed w')| := by
  let d := moved e z p
  have hd : a ≤ d ⬝ᵥ embed w := by
    unfold d moved subtract
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,embed_dot,embed_dot,front_embed]
    exact hp
  let f := outwardUnit (d ⬝ᵥ u)
  refine ⟨(f*H) • w,?_,?_⟩
  · intro j
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,show |f|=1 from outward_abs _,
      one_mul,abs_of_nonneg hH]
    exact mul_le_of_le_one_right hH (hw j)
  rw [←moved_eval,embed_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,mul_assoc,
    outward_add _ (mul_nonneg hH (ha.trans hd))]
  rw [mul_comm a]
  exact (mul_le_mul_of_nonneg_left hd hH).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem first_test (z : Vec 4) (e : ℝ) :
    ∃ i, (test i ⬝ᵥ front3 z)/(ray e ⬝ᵥ z) ≤ 0 := by
  by_contra! h
  have he : ∑ i, (test i ⬝ᵥ front3 z)/(ray e ⬝ᵥ z) = 0 := by
    rw [←Finset.sum_div]
    simp only [test_eval,Fin.sum_univ_three]
    ring
  exact he.not_gt (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty)

theorem choose_equal (he : 0 ≤ e) (hH : 0 < H)
    (hh : 16+q+q*q ≤ (7/9)^2*(4*H)) (a : ℝ) (z u : Vec 4) :
    ∃ w ∈ box 3 H, projected (equal a) (7/9) q (hat e z (u+embed w)) := by
  obtain ⟨i,hi⟩ := first_test z e
  let w : Vec 3 := (2:ℝ) • axis i - 1
  have hw : w ∈ box 3 1 := by
    intro j
    simp only [w,Pi.sub_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,axis]
    split <;> norm_num
  have hew : ray e ⬝ᵥ embed w = e := by
    rw [ray_dot]
    fin_cases i <;> norm_num [embed,w,axis]
  have hp : test i ⬝ᵥ w = 4 := by
    rw [test_eval,Fin.sum_univ_three]
    fin_cases i <;> norm_num [w,axis]
  obtain ⟨w',hw',hh'⟩ := boost (a := 4) (z := z) (e := e) u (test i) w hw hH.le
    (by rw [hp,hew];linarith [mul_nonpos_of_nonpos_of_nonneg hi he]) (by norm_num)
  exact ⟨w',hw',equal_score a hH hh hh'⟩

