module

public import PeakReview.Proofs.PassiveSlope

/-! Signed changes of both row and regressor coordinates in the two reflection hypotheses. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Passive

variable {a b h m e f A B C F J X Y Z U W R M L T : ℝ}

open Reflect

variable {z p u d q v : Point} {μ ν : ℝ}

variable {i : Fin 2} {s : Point} {c t : ℝ}

def turn (i : Fin 2) (s : Point) (c : ℝ) (w : Point) : Point :=
  ![c*s i*w i,c*s (other i)*w (other i)]

theorem eval_turn (hs : ∀ i, |s i| = 1) (i : Fin 2) (c : ℝ) (w z : Point) :
    turn i s c w ⬝ᵥ turn i s 1 z = c*(w ⬝ᵥ z) := by
  rw [dot 0,show other 0=1 from rfl,dot i w]
  simp only [turn,cons_val_zero,cons_val_one,one_mul]
  linear_combination c*w i*z i * (coord_square (hs i)) +
    c*w (other i)*z (other i)*(coord_square (hs (other i)))

theorem widths (hs : ∀ i, |s i| = 1) (i : Fin 2) (z : Point) :
    width (turn i s 1 z) = width z := by
  simp only [width,turn,cons_val_zero,cons_val_one,abs_mul,hs,one_mul]
  fin_cases i
  · rfl
  exact add_comm _ _

theorem turn_box (hs : ∀ i, |s i| = 1) (i : Fin 2) (hc : |c|=1)
    (hp : p ∈ box 2 1) : turn i s c p ∈ box 2 1 := by
  have h (j) : |c*s j*p j| ≤ 1 := by rw [abs_mul,abs_mul,hc,hs,one_mul,one_mul];exact hp j
  intro j
  fin_cases j
  · exact h i
  exact h (other i)

theorem turn_both (hs : ∀ i, |s i| = 1) (i : Fin 2) (hc : |c|=1) (ht : |t|=1)
    (hp : p+d ∈ box 2 1) (hm : p-d ∈ box 2 1) :
    turn i s c p + turn i s t d ∈ box 2 1 ∧ turn i s c p - turn i s t d ∈ box 2 1 := by
  have h (j) : |c*s j*p j+t*s j*d j| ≤ 1 ∧ |c*s j*p j-t*s j*d j| ≤ 1 := by
    rw [abs_pair,abs_mul,abs_mul,abs_mul,abs_mul,hc,ht,hs,one_mul,one_mul,one_mul]
    exact abs_pair.mp ⟨hp j,hm j⟩
  constructor <;> intro j <;> fin_cases j
  · exact (h i).1
  · exact (h (other i)).1
  · exact (h i).2
  exact (h (other i)).2

theorem turn_center (hs : ∀ i, |s i| = 1) (i : Fin 2) (hc : |c|=1)
    (he : |2*μ-u ⬝ᵥ z| ≤ width z) :
    |2*(c*μ)-turn i s c u ⬝ᵥ turn i s 1 z| ≤ width (turn i s 1 z) := by
  rw [eval_turn hs,widths hs,show 2*(c*μ)-c*(u ⬝ᵥ z)=c*(2*μ-u ⬝ᵥ z) by ring,abs_mul,hc,one_mul]
  exact he

theorem turn_strip (hs : ∀ i, |s i| = 1) (i : Fin 2) (hc : |c|=1) (u z : Point) (X μ : ℝ) :
    |c*X+c*μ-turn i s c u ⬝ᵥ turn i s 1 z| = |X+μ-u ⬝ᵥ z| := by
  rw [eval_turn hs,←mul_add,←mul_sub,abs_mul,hc,one_mul]

theorem turn_trial (hs : ∀ i, |s i| = 1) (i : Fin 2) (hc : |c|=1) (ht : |t|=1)
    (hi : Reflect.Trial p d u z X μ) :
    Reflect.Trial (turn i s c p) (turn i s t d) (turn i s c u) (turn i s 1 z) (c*X) (c*μ) := by
  obtain ⟨hp,hm⟩ := turn_both hs i hc ht hi.plus hi.minus
  refine ⟨hp,hm,turn_box hs i hc hi.last,?_,?_,?_⟩
  · rw [turn_strip hs _ hc,eval_turn hs,abs_mul,ht,one_mul];exact hi.pair
  · rw [turn_strip hs _ hc];exact hi.res
  intro β hβ
  have he := hi.center (c*β*t) (by rw [abs_mul,abs_mul,hc,ht,one_mul,mul_one];exact hβ)
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,eval_turn hs,eval_turn hs,widths hs]
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at he
  rw [show 2*(c*μ)-(c*(p ⬝ᵥ z)-β*(t*(d ⬝ᵥ z))) =
      c*(2*μ-(p ⬝ᵥ z-c*β*t*(d ⬝ᵥ z))) by linear_combination -β*t*(d ⬝ᵥ z)*coord_square hc,
    abs_mul,hc,one_mul]
  exact he

theorem turn_second (hs : ∀ i, |s i| = 1) (i : Fin 2) (hc : |c|=1)
    (hj : Second q v z Y ν) :
    Second (turn i s c q) (turn i s c v) (turn i s 1 z) (c*Y) (c*ν) := by
  refine ⟨turn_box hs i hc hj.left,turn_box hs i hc hj.right,?_,?_,turn_center hs i hc hj.center⟩
  · rw [turn_strip hs _ hc];exact hj.res
  rw [turn_strip hs _ hc];exact hj.res'

theorem half_turn (i : Fin 2) (s : Point) (c : ℝ) (p u : Point) :
    half (turn i s c p) (turn i s c u) = turn i s c (half p u) := by
  ext j
  fin_cases j <;> simp [half,turn] <;> ring

