module

public import PeakReview.Proofs.SquareChoice

/-! The coefficient parallelepiped when the largest first coordinate dominates the others. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

def tang (s : Vec 4) (i : Fin 4) := axis i - (s i / s 0) • axis 0

theorem tang_eval (s u : Vec 4) (i : Fin 4) :
    tang s i ⬝ᵥ u = res s u 0 i := by
  rw [tang,sub_dotProduct,smul_dotProduct,dotProduct_comm (axis i),
    dotProduct_comm (axis 0),dot_axis,dot_axis,smul_eq_mul,res]
  ring

theorem tang_own (hs : 0 < s 0) (i : Fin 4) : tang s i ⬝ᵥ s = 0 := by
  rw [tang_eval,res,div_self hs.ne',mul_one,sub_self]

theorem dom_plate {a b : ℝ} (ha : 3 < a) (hb : 1 ≤ b) (h : b+2 ≤ a) :
    let s := (![a,b,1,1] : Vec 4)
    plate s (tang s 3) (tang s 1) (tang s 2) := by
  intro s f d e hf hd he
  have ha' : 0 < a := by linarith
  have hs : 0 < s 0 := ha'
  constructor
  · intro i
    fin_cases i
    · have hx : |d*b+e+f| ≤ a := by
        have hdb : |d*b| ≤ b := by
          rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ b)]
          exact mul_le_of_le_one_left (by linarith) hd
        linarith [abs_add_le (d*b) e,abs_add_le (d*b+e) f]
      have hu : (d • tang s 1 + e • tang s 2 + f • tang s 3) 0 = -(d*b+e+f)/a := by
        norm_num [tang,axis,s]
        ring
      change |(d • tang s 1 + e • tang s 2 + f • tang s 3) 0| ≤ 1
      rwa [hu,abs_div,abs_of_pos ha',div_le_one ha',abs_neg]
    · simpa [axis,tang] using hd
    · simpa [axis,tang] using he
    · simpa [axis,tang] using hf
  simp only [add_dotProduct,smul_dotProduct,tang_own hs,smul_zero,add_zero]

theorem max_dom {a b : ℝ} (hb : 1 ≤ b) (h : b+2 ≤ a) :
    let s := (![a,b,1,1] : Vec 4)
    s 0 = ‖s‖ := by
  intro s
  have ha : 0 < a := by linarith
  refine le_antisymm ((le_abs_self _).trans (abs_coord _ _))
    ((norm_iff ha.le).mpr ?_)
  intro i
  fin_cases i <;> simp [s,abs_of_pos ha,abs_of_pos (zero_lt_one.trans_le hb)] <;> linarith

theorem dom_touch (ha : 3 < a) (h : ∀ i, |res ![a,1,1,1] z 0 i| ≤ |res ![a,1,1,1] z 0 3|)
    (hp : 0 < |res ![a,1,1,1] z 0 3|) :
    0 < B ![a,1,1,1] z ∧ touches ![a,1,1,1] z 3 := by
  let s : Vec 4 := ![a,1,1,1]
  have h0 : 0 < s 0 := by change 0 < a;linarith
  have h1 : 3 < s 0 := ha
  change 0 < |res s z 0 3| at hp
  change ∀ i, |res s z 0 i| ≤ |res s z 0 3| at h
  apply touch_of (j := 0)
  · rw [res_area h0];exact mul_pos h0 hp
  intro i j _ _
  rw [res_area h0]
  by_cases hi : i=0
  · rw [hi,area_abs,res_area h0]
    exact mul_le_mul_of_nonneg_left (h j) h0.le
  by_cases hj : j=0
  · rw [hj,res_area h0]
    exact mul_le_mul_of_nonneg_left (h i) h0.le
  have he (k : Fin 4) (hk : k ≠ 0) : s k = 1 := by fin_cases k <;> first | contradiction | rfl
  have hd : area s z i j = res s z 0 i - res s z 0 j := by
    unfold area res
    rw [he i hi,he j hj];ring
  rw [hd]
  apply (abs_sub _ _).trans
  exact (add_le_add (h i) (h j)).trans (by nlinarith)

