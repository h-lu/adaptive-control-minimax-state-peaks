module

public import PeakReview.Proofs.TripleCenter

/-! Moving within a two-coordinate slice until an entry is a sign. -/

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

theorem edge_pos {t : Vec 3} (ht : 0 < t 1) (ht' : 0 < t 2)
    (hp : p ∈ box 3 1) (ho : p ⬝ᵥ t = 0) (y : Vec 3)
    (h : 0 ≤ y 1/t 1-y 2/t 2) :
    ∃ d ∈ box 3 1, d ⬝ᵥ t = 0 ∧ p ⬝ᵥ y ≤ d ⬝ᵥ y ∧ (|d 1|=1 ∨ |d 2|=1) := by
  let a := (1-p 1)*t 1
  let b := (p 2+1)*t 2
  let r := min a b
  have h1 := abs_le.mp (hp 1)
  have h2 := abs_le.mp (hp 2)
  have h0 : 0 ≤ r := le_min (mul_nonneg (by linarith) ht.le)
    (mul_nonneg (by linarith) ht'.le)
  let d : Vec 3 := ![p 0,p 1+r/t 1,p 2-r/t 2]
  have he (u : Vec 3) : d ⬝ᵥ u = p ⬝ᵥ u+r*(u 1/t 1-u 2/t 2) := by
    simp [d,dotProduct,Fin.sum_univ_three];ring
  refine ⟨d,?_,by rw [he,ho,div_self ht.ne',div_self ht'.ne'];ring,
    by rw [he];exact le_add_of_nonneg_right (mul_nonneg h0 h),?_⟩
  · intro i
    fin_cases i
    · exact hp 0
    · change |p 1+r/t 1| ≤ 1
      have hr : r/t 1 ≤ 1-p 1 := (div_le_iff₀ ht).mpr (min_le_left _ _)
      rw [abs_le];constructor <;> linarith [div_nonneg h0 ht.le]
    change |p 2-r/t 2| ≤ 1
    have hr : r/t 2 ≤ p 2+1 := (div_le_iff₀ ht').mpr (min_le_right _ _)
    rw [abs_le];constructor <;> linarith [div_nonneg h0 ht'.le]
  rcases le_total a b with hl|hl
  · left
    change |p 1+min a b/t 1| = 1
    rw [min_eq_left hl,show a = (1-p 1)*t 1 from rfl,mul_div_cancel_right₀ _ ht.ne',
      add_sub_cancel,abs_one]
  right
  change |p 2-min a b/t 2| = 1
  rw [min_eq_right hl,show b = (p 2+1)*t 2 from rfl,mul_div_cancel_right₀ _ ht'.ne',
    sub_add_cancel_left,abs_neg,abs_one]

theorem edge {t : Vec 3} (ht : 0 < t 1) (ht' : 0 < t 2)
    (hp : p ∈ box 3 1) (ho : p ⬝ᵥ t = 0) (y : Vec 3) :
    ∃ d ∈ box 3 1, d ⬝ᵥ t = 0 ∧ |p ⬝ᵥ y| ≤ |d ⬝ᵥ y| ∧ (|d 1|=1 ∨ |d 2|=1) := by
  let f := outwardUnit (p ⬝ᵥ y)
  have hf : f * (p ⬝ᵥ y) = |p ⬝ᵥ y| := outward_mul _
  have hs : |f| ≤ 1 := (outward_abs _).le
  let g := f • p
  have hg : g ∈ box 3 1 := box_scalar hp hs
  have hg' : g ⬝ᵥ t = 0 := by rw [show g=f • p from rfl,smul_dotProduct,ho,smul_zero]
  have hgy : g ⬝ᵥ y = |p ⬝ᵥ y| := by rw [show g=f • p from rfl,smul_dotProduct,smul_eq_mul,hf]
  rcases le_total 0 (y 1/t 1-y 2/t 2) with h|h
  · obtain ⟨d,hd,hd',he,hs⟩ := edge_pos ht ht' hg hg' y h
    exact ⟨d,hd,hd',hgy.ge.trans (he.trans (le_abs_self _)),hs⟩
  obtain ⟨d,hd,hd',he,hs⟩ := edge_pos ht ht' (neg_box hg)
    (by rw [neg_dotProduct,hg',neg_zero]) (-y) (by simp only [Pi.neg_apply,neg_div];linarith)
  rw [neg_dotProduct,dotProduct_neg,neg_neg,hgy,dotProduct_neg] at he
  exact ⟨d,hd,hd',he.trans (neg_le_abs _),hs⟩

