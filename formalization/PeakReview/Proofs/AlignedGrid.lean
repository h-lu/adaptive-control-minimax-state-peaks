module

public import PeakReview.Proofs.AxisGrid

/-! A common reversal of the two witnesses preserves their separation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

namespace E7

local notation "N₀" => tScale
variable {J I : ZI} {i : Fin 32} {j : Fin 2} {p : Bool}

def align (Q : Ray) (v f : Point) := if v = front Q v then f else -f

theorem align_abs (Q : Ray) (v f : Point) (j : Fin 2) :
    |align Q v f j| = |f j| := by
  unfold align
  split
  · rfl
  exact abs_neg _

theorem align_value (hv : rayIn N Q v) (f : Point) :
    align Q v f ⬝ᵥ front Q v = f ⬝ᵥ v := by
  unfold align
  split
  · next he => exact congrArg (fun x => f ⬝ᵥ x) he.symm
  next he =>
    conv => rhs;rw [(front_cases hv).resolve_left he,dotProduct_neg]
    exact neg_dotProduct _ _

theorem abs_front (hz : rayIn N T z) (f : Point) :
    |f ⬝ᵥ front T z| = |f ⬝ᵥ z| := by
  rcases front_cases hz with he|he <;> conv => rhs;rw [he]
  rw [dotProduct_neg,abs_neg]

theorem abs_align (hz : rayIn N T z) (Q : Ray) (v f : Point) :
    |align Q v f ⬝ᵥ front T z| = |f ⬝ᵥ z| := by
  rw [abs_front hz,align];split
  · rfl
  rw [neg_dotProduct,abs_neg]

def score (P Q : Ray) (x v f : Point) := align Q v f ⬝ᵥ front P x

theorem abs_score (hx : rayIn N P x) (Q : Ray) (v f : Point) :
    |score P Q x v f| = |f ⬝ᵥ x| := abs_align hx Q v f

theorem score_gap (hx : rayIn N P x) (Q : Ray) (v f y : Point) :
    |score P Q x v f - score P Q x v y| = |(f-y) ⬝ᵥ x| := by
  rw [←abs_score hx Q v]
  unfold score align
  split
  · rw [sub_dotProduct]
  rw [neg_dotProduct,neg_dotProduct,neg_dotProduct,sub_dotProduct];congr 1;ring

theorem orient_abs (p : Bool) (s : ℝ) : orient p s ≤ |s| := by
  cases p
  · exact neg_le_abs _
  exact le_abs_self _

theorem scores {F G : Bool → ℤ} (hn : 0 < N)
    (he : ∀ p, (N:ℝ)*orient p s ≤ F p) (hh : ∀ p, (N:ℝ)*orient p t ≤ G p) :
    (N:ℝ)*|s-t| ≤ ((max (F true+G false) (F false+G true):ℤ):ℝ) := by
  rw [←abs_of_pos (num hn),←abs_mul,Int.cast_max]
  rw [Int.cast_add,Int.cast_add]
  apply abs_le'.mpr
  constructor
  · apply le_max_of_le_left
    have h₁ : (N:ℝ)*s ≤ F true := he true
    have h₂ : (N:ℝ)*(-t) ≤ G false := hh false
    linarith only [h₁,h₂]
  apply le_max_of_le_right
  have h₁ : (N:ℝ)*(-s) ≤ F false := he false
  have h₂ : (N:ℝ)*t ≤ G true := hh true
  linarith only [h₁,h₂]

theorem same_scores {F : Bool → ℤ} (hn : 0 < N)
    (he : ∀ p, (N:ℝ)*orient p s ≤ F p) (hh : ∀ p, (N:ℝ)*orient p t ≤ F p) :
    (N:ℝ)*|s-t| ≤ ((F true+F false:ℤ):ℝ) := by
  simpa only [add_comm (F false) (F true),max_self] using scores hn he hh

