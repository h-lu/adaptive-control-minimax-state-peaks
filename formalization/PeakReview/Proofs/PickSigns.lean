module

public import PeakReview.Proofs.ChartLoss
public import PeakReview.Proofs.FirstLoss
public import PeakReview.Proofs.FirstPair

/-! Implement the signed permutation on actual plant rows and the optional reversal of the prediction. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

def main (b : SwitchPair) := dominant b.Z
def side (b : SwitchPair) := other (main b)
def col (b : SwitchPair) (i : Fin 2) := if i = 0 then main b else side b
def row (b : SwitchPair) : Fin 2 := if b.i = main b then 0 else 1
def coord (b : SwitchPair) (f : Point) (i : Fin 2) := outwardUnit (b.Z i)*f i

theorem row_zero (b : SwitchPair) : row b = 0 ↔ b.i = main b := by
  simp [row]

theorem at_row (b : SwitchPair) : col b (row b) = b.i := by
  rcases Plane.cases (main b) b.i with h|h
  · simp [row,col,h.symm]
  have hn : b.i ≠ main b := by rw [←h];exact other_ne _
  simp [row,col,hn,side,h]

@[simp] theorem coord_abs (b : SwitchPair) (f : Point) (i : Fin 2) :
    |coord b f i| = |f i| := by rw [coord,abs_mul,outward_abs,one_mul]

theorem coord_product (b : SwitchPair) (f d : Point) (i : Fin 2) :
    coord b f i * coord b d i = f i*d i := by
  rw [coord,coord,mul_mul_mul_comm,coord_square (outward_abs _),one_mul]

theorem coords (b : SwitchPair) (x y : ℝ) :
    ∃ f, coord b f (main b) = x ∧ coord b f (side b) = y := by
  refine ⟨pt (main b) (outwardUnit (b.Z (main b))*x) (outwardUnit (b.Z (side b))*y),?_,?_⟩
  · rw [coord,at_self,←mul_assoc,coord_square (outward_abs _),one_mul]
  rw [coord,side,at_other,←mul_assoc,coord_square (outward_abs _),one_mul]

theorem dot_coords (b : SwitchPair) (f d : Point) :
    f ⬝ᵥ d = coord b f (main b)*coord b d (main b)+coord b f (side b)*coord b d (side b) := by
  rw [coord_product,coord_product];exact dot (main b) _ _

def rev (b : SwitchPair) := outwardUnit (coord b b.V (main b))
def flip (b : SwitchPair) := -outwardUnit (coord b b.d (side b))
def scale (b : SwitchPair) := 1/‖b.Z‖

def chart (b : SwitchPair) : Chart :=
  ⟨scale b,scale b*|b.Z (side b)|,1/b.D,flip b*coord b b.d (main b),|b.d (side b)|,
    scale b*|b.V (main b)|,scale b*(rev b*coord b b.V (side b))⟩

@[simp] theorem rev_abs (b : SwitchPair) : |rev b| = 1 := outward_abs _
@[simp] theorem flip_abs (b : SwitchPair) : |flip b| = 1 := by rw [flip,abs_neg,outward_abs]

theorem leading (b : SwitchPair) :
    rev b*coord b b.V (main b) = |b.V (main b)| := by rw [rev,outward_mul,coord_abs]

theorem trailing (b : SwitchPair) :
    flip b*coord b b.d (side b) = -(chart b).b := by
  rw [flip,neg_mul,outward_mul,coord_abs];rfl

theorem abs_a (b : SwitchPair) : |(chart b).a| = |b.d (main b)| := by
  simp [chart,abs_mul]

theorem pos (h : b.valid) : 0 < (chart b).p :=
  one_div_pos.mpr (firstLoss b h).1

theorem mul_Z (h : b.valid) : (chart b).p*‖b.Z‖ = 1 :=
  one_div_mul_cancel (firstLoss b h).1.ne'

theorem abs_y (h : b.valid) : |(chart b).y| = (chart b).p*|b.V (side b)| := by
  change |(chart b).p*(rev b*coord b b.V (side b))| = _
  rw [abs_mul,abs_mul,rev_abs,one_mul,coord_abs,abs_of_pos (pos h)]

theorem sum_Z (h : b.valid) : (chart b).p*oneNorm b.Z = 1+(chart b).k := by
  rw [Gain.sum_abs _ (main b),main,Gain.max_abs,mul_add,mul_Z h];rfl

theorem sum_V (h : b.valid) : (chart b).p*oneNorm b.V = (chart b).x+|(chart b).y| := by
  rw [Gain.sum_abs _ (main b),mul_add,abs_y h];rfl

