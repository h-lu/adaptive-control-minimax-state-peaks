module

public import PeakReview.Proofs.SecondBudget

/-! Perturb the two ambiguity widths and scale the four entries and disturbances together. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

namespace Pair

variable {d : Pair} {first : Bool}

variable {a b ε : ℝ}

def mix (u v ε : ℝ) := (1-ε)*u+ε*v
def perturb (d : Pair) (a b ε : ℝ) : Pair :=
  ⟨mix d.a a ε,mix d.b b ε,(1-ε)*d.h,(1-ε)*d.m,(1-ε)*d.e,(1-ε)*d.f,
    (1-ε)*d.w,(1-ε)*d.y,d.Z,d.t⟩

theorem mix_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (he : 0 < ε) (he' : ε < 1) :
    0 < mix x y ε := add_pos_of_nonneg_of_pos
  (mul_nonneg (sub_nonneg.mpr he'.le) hx) (mul_pos he hy)

theorem mix_lt {x y c : ℝ} (hx : x ≤ c) (hy : y < c) (he : 0 < ε) (he' : ε < 1) :
    mix x y ε < c := by
  unfold mix
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr he'.le),mul_lt_mul_of_pos_left hy he]

theorem mix_abs {x y c : ℝ} (hx : |x| ≤ c) (hy : |y| < c) (he : 0 < ε) (he' : ε < 1) :
    |mix x y ε| < c := by
  apply lt_of_le_of_lt _ (mix_lt hx hy he he')
  unfold mix
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos he,abs_of_pos (sub_pos.mpr he')]

theorem mix_bound {x y c : ℝ} (hx : |x| ≤ 1-c) (hy : y ≤ 1) (he : 0 < ε) (he' : ε < 1) :
    |(1-ε)*x| ≤ 1-mix c y ε := by
  rw [abs_mul,abs_of_pos (sub_pos.mpr he'),mix]
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr he'.le),
    mul_le_mul_of_nonneg_left hy he.le]

theorem pert_r (d : Pair) (a b ε : ℝ) : (d.perturb a b ε).r = mix d.r (a*d.Z+b*d.t) ε := by
  simp only [perturb,r,mix];ring

theorem pert_s (d : Pair) (a b ε : ℝ) :
    (d.perturb a b ε).s = (1-ε)*mix d.s (a*d.X+b*d.Y) ε := by
  simp only [perturb,s,X,Y,mix];ring

theorem shrink {x c : ℝ} (hx : |x| ≤ c) (he : 0 < ε) (he' : ε < 1) : |(1-ε)*x| ≤ c := by
  rw [abs_mul,abs_of_pos (sub_pos.mpr he')]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ he.le)).trans hx

theorem Good.perturb (H : d.Good) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hr : |a*d.Z+b*d.t| < 1) (he : 0 < ε) (he' : ε < 1) : (d.perturb a b ε).Good := by
  refine ⟨(mix_pos H.a ha.1 he he').le,(mix_pos H.b hb.1 he he').le,
    mix_bound H.h ha.2.le he he',mix_bound H.m hb.2.le he he',
    shrink H.e he he',shrink H.f he he',?_,shrink H.y he he'⟩
  rw [pert_r]
  have h : |mix d.r (a*d.Z+b*d.t) ε| ≤ mix |d.r| |a*d.Z+b*d.t| ε := by
    unfold mix
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos he,abs_of_pos (sub_pos.mpr he')]
  exact (mix_bound H.w hr.le he he').trans (sub_le_sub_left h _)

theorem Legal.perturb (H : d.Legal first) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hr : |a*d.Z+b*d.t| < 1) (he : 0 < ε) (he' : ε < 1) : (d.perturb a b ε).Legal first := by
  cases first
  · exact (show d.swap.Good from H).perturb hb ha
      (by change |b*d.t+a*d.Z| < 1;rwa [add_comm]) he he'
  exact (show d.Good from H).perturb ha hb hr he he'

