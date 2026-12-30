module

public import PeakReview.Proofs.BalanceFlip
public import PeakReview.Proofs.SquareChoice

/-! Coordinates on the balanced central section and normalization of its one-dimensional kernel. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Balanced

variable {K C P G H X Y t B : ℝ} {d p Z V : Vec 4}

def L (b : ℝ) (V : Vec 4) (i : Fin 4) := V i+b*V 0-(1+b)*V 1

def comb (j i : Fin 4) (b c x y : ℝ) : Vec 4 :=
  (b*x+c*y) • axis 0 - ((1+b)*x+(1+c)*y) • axis 1 + x • axis j + y • axis i

structure Pair (Z : Vec 4) (j i : Fin 4) (b c : ℝ) : Prop where
  idx : j=2 ∧ i=3 ∨ j=3 ∧ i=2
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  gap : |b-c| ≤ 1
  bz : b*(Z 0-Z 1) = Z 1-Z j
  cz : c*(Z 0-Z 1) = Z 1-Z i

theorem Pair.flip (h : Pair Z j i b c) : Pair Z i j c b :=
  ⟨by rcases h.idx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide,h.c0,h.b0,
    by rw [abs_sub_comm];exact h.gap,h.cz,h.bz⟩

theorem Pair.slots (h : Pair Z j i b c) : Slots 0 1 j i := by
  rcases h.idx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> decide

theorem Pair.coords (h : Pair Z j i b c) (x y : ℝ) :
    comb j i b c x y 0 = b*x+c*y ∧
    comb j i b c x y 1 = -((1+b)*x+(1+c)*y) ∧
    comb j i b c x y j = x ∧ comb j i b c x y i = y := by
  rcases h.idx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [comb,axis]

theorem comb_dot (j i : Fin 4) (b c x y : ℝ) (V : Vec 4) :
    comb j i b c x y ⬝ᵥ V = x*L b V j + y*L c V i := by
  rw [dotProduct_comm,comb]
  simp only [dotProduct_add,dotProduct_sub,dotProduct_smul,dot_axis,smul_eq_mul,L]
  ring

theorem Pair.inside (h : Pair Z j i b c) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h0 : |b*x+c*y| ≤ 1)
    (h1 : |(1+b)*x+(1+c)*y| ≤ 1) : comb j i b c x y ∈ W Z := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨he0,he1,hej,hei⟩ := h.coords x y
    intro k
    have hi : k=0 ∨ k=1 ∨ k=j ∨ k=i := by
      rcases h.idx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    rcases hi with rfl|rfl|rfl|rfl
    · rwa [he0]
    · rwa [he1,abs_neg]
    · rwa [hej]
    rwa [hei]
  · rw [comb_dot];simp [L]
  rw [comb_dot]
  unfold L
  linear_combination x*h.bz+y*h.cz

def normal (j i : Fin 4) (b c t : ℝ) :=
  comb j i b c (-t/denom b c t) (1/denom b c t)

theorem denom_pos (b c t : ℝ) : 0 < denom b c t := zero_lt_one.trans_le (le_max_left _ _)

theorem Pair.normal_inside (h : Pair Z j i b c) (ht : |t| ≤ 1) :
    normal j i b c t ∈ W Z := by
  have hd := denom_pos b c t
  have h0 : 1 ≤ denom b c t := le_max_left _ _
  have h₁ : |offset b c t| ≤ denom b c t := le_max_right _ _
  have ht' := abs_le.mp ht
  apply h.inside
  · rw [abs_div,abs_neg,abs_of_pos hd,div_le_one hd];exact ht.trans h0
  · rw [abs_div,abs_one,abs_of_pos hd,div_le_one hd];exact h0
  · rw [show b * (-t / denom b c t) + c * (1 / denom b c t) =
      (c-b*t)/denom b c t by ring,abs_div,abs_of_pos hd,div_le_one hd,abs_le]
    have hr := (abs_le.mp h₁).2
    unfold offset at hr
    constructor
    · nlinarith [h.b0,(abs_le.mp h.gap).2]
    linarith
  rw [show (1+b) * (-t / denom b c t) + (1+c) * (1 / denom b c t) =
      offset b c t/denom b c t by unfold offset;ring,
    abs_div,abs_of_pos hd,div_le_one hd]
  exact h₁

theorem normal_orth (he : L c V i = t*L b V j) : normal j i b c t ⬝ᵥ V = 0 := by
  rw [normal,comb_dot,he];ring


theorem Pair.normal_abs (h : Pair Z j i b c) (t : ℝ) :
    |normal j i b c t 1| = |offset b c t|/denom b c t ∧
    |normal j i b c t j| = |t|/denom b c t ∧
    |normal j i b c t i| = 1/denom b c t := by
  have hd := denom_pos b c t
  obtain ⟨_,h1,hj,hi⟩ := h.coords (-t/denom b c t) (1/denom b c t)
  simp only [normal,h1,hj,hi,abs_neg,abs_div,abs_of_pos hd,abs_one,and_true]
  rw [show (1+b) * (-t / denom b c t) + (1+c) * (1 / denom b c t) =
      offset b c t/denom b c t by unfold offset;ring,abs_div,abs_of_pos hd]

theorem Pair.normal_unit (h : Pair Z j i b c) (t : ℝ) :
    |normal j i b c t 1| = 1 ∨ |normal j i b c t i| = 1 := by
  obtain ⟨h1,_,hi⟩ := h.normal_abs t
  rw [h1,hi,denom]
  rcases le_total 1 |offset b c t| with he|he
  · left;rw [max_eq_right he,div_self (by linarith)]
  right;rw [max_eq_left he,div_one]

theorem Pair.normal_weight (h : Pair Z j i b c) (t : ℝ) :
    ∃ m : Fin 4, m ≠ 0 ∧ m ≠ i ∧ |normal j i b c t i| + |normal j i b c t m| =
      weight b c t / denom b c t := by
  obtain ⟨h1,hj,hi⟩ := h.normal_abs t
  rcases le_total |t| |offset b c t| with he|he
  · exact ⟨1,h.slots.ik,h.slots.im,by rw [hi,h1,←add_div,weight,max_eq_right he]⟩
  exact ⟨j,h.slots.lk,h.slots.lm,by rw [hi,hj,←add_div,weight,max_eq_left he]⟩

