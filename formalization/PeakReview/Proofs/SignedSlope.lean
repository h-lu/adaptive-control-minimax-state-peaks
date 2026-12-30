module

public import PeakReview.Proofs.Reorient

/-! The sharp signed estimate in the original ordering of the rows. -/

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

variable {x s : Point} {i : Fin 2} {η t : ℝ}

theorem eval_signed (hs : ∀ i, |s i| = 1) (ht : |t|=1) (i j : Fin 2) (w x : Point) :
    turn i s (t*s j) w 0 * (t*s i*x i) + turn i s (t*s j) w 1 * (t*s (other i)*x (other i))
      = s j*(w ⬝ᵥ x) := by
  rw [dot i]
  have h (k : Fin 2) : t*s j*s k*w k*(t*s k*x k) = s j*(w k*x k) := by
    rw [show t*s j*s k*w k*(t*s k*x k)=t*t*(s k*s k)*(s j*(w k*x k)) by ring,
      coord_square ht,coord_square (hs k),one_mul,one_mul]
  change t*s j*s i*w i*(t*s i*x i)+t*s j*s (other i)*w (other i)*(t*s (other i)*x (other i)) = _
  rw [h,h,mul_add]

theorem signed_sharp (hi : Reflect.Trial p d u z X μ) (hj : Second q v z Y ν)
    (hu : |2*μ-u ⬝ᵥ z| ≤ width z) (hx : x i = X) (hy : x (other i) = Y)
    (hs : ∀ j, |s j|=1) (hη : |η|=1) (hd : ∀ j, η*s j*d j = |d j|) :
    |d i| * (s i*(half p u ⬝ᵥ x)) + |d (other i)| * (s (other i)*(half q v ⬝ᵥ x)) ≤
      3+(2-|d (other i)|+|d i|/2)* |d ⬝ᵥ x| := by
  subst X Y
  let t := outwardUnit (η*(d ⬝ᵥ x))
  have ht : |t|=1 := outward_abs _
  have h (j) : |t*s j|=1 := by rw [abs_mul,ht,hs,one_mul]
  let d' := turn i s η d
  have ha : d' 0=|d i| := hd _
  have hb : d' 1=|d (other i)| := hd _
  have he : d' 0*(t*s i*x i)+d' 1*(t*s (other i)*x (other i)) = |d ⬝ᵥ x| := by
    have h' (j) : η*s j*d j*(t*s j*x j) = t*η*(d j*x j) := by
      linear_combination t*η*d j*x j*coord_square (hs j)
    change η*s i*d i*(t*s i*x i)+η*s (other i)*d (other i)*(t*s (other i)*x (other i)) = _
    rw [h',h',←mul_add,←dot i,mul_assoc,show t*(η*(d ⬝ᵥ x)) = _ from outward_mul _,abs_mul,hη,one_mul]
  have h₁ := turn_trial hs i (h i) hη hi
  have h₂ := turn_second hs i (h (other i)) hj
  have h' := sharp h₁ h₂ (turn_center hs _ (h _) hu)
    (show 0 ≤ d' 0 by rw [ha];exact abs_nonneg _)
    (show 0 ≤ d' 1 by rw [hb];exact abs_nonneg _)
    (he.symm ▸ abs_nonneg (d ⬝ᵥ x))
  unfold d' at he ha hb
  rw [he,ha,hb,half_turn,half_turn,eval_signed hs ht,eval_signed hs ht] at h'
  exact h'

