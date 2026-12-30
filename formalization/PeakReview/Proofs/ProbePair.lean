module

public import PeakReview.Proofs.ProbeSigns

/-! Reconstructing the normalized center row and the two disturbances from observed pairs. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Blocks

open Store

variable {r : Run} {v f : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool}

variable {lam : ℝ} {ε g : Point} {B : Probe} {H : Plant 2}

def ave (f g : Point) := (1/2 : ℝ) • (f+g)
def gap (f g : Point) := (1/2 : ℝ) • (f-g)

theorem pair_plus (f g : Point) : ave f g+gap f g = f := by
  unfold ave gap;module
theorem pair_minus (f g : Point) : ave f g-gap f g = g := by
  unfold ave gap;module

theorem pair_bound (hf : f ∈ box 2 1) (hg : g ∈ box 2 1) (j) :
    |ave f g j| + |gap f g j| ≤ 1 := by
  rw [←abs_pair,←Pi.add_apply,←Pi.sub_apply,pair_plus,pair_minus]
  exact ⟨hf j,hg j⟩

theorem pair_measure (hf : |f ⬝ᵥ x-y i| ≤ 1) (hg : |g ⬝ᵥ x-y i| ≤ 1) :
    |y i-ave f g ⬝ᵥ x|+|gap f g ⬝ᵥ x| ≤ 1 := by
  rw [abs_sub_comm,←abs_pair,sub_add_eq_add_sub,sub_right_comm _ (y i),
    ←add_dotProduct,←sub_dotProduct,pair_plus,pair_minus]
  exact ⟨hf,hg⟩

theorem Raw.second_row (h : Raw r t z lam) (hr : r.valid) (hf : both r t i f) :
    |normRow r.D f ⬝ᵥ (r.D • r.x t) - (r.x (t+1) - (-r.D*lam) • r.x t) i| ≤ 1 := by
  rw [eval_norm (pos hr),←h.cmd]
  exact hf.2.2

def combo (i : Fin 2) (r : Run) (f g : Point) : Plant 2 :=
  Matrix.of fun k => if k=i then ave f g else normRow r.D (r.A k)

@[simp] theorem combo_self (i : Fin 2) (r : Run) (f g : Point) :
    combo i r f g i = ave f g := ite_eq_left rfl

@[simp] theorem combo_other (i : Fin 2) (r : Run) (f g : Point) :
    combo i r f g (other i) = normRow r.D (r.A (other i)) := ite_eq_right (other_ne i)

theorem joint_bound (z x : Point) (hf : |f ⬝ᵥ z-x i| ≤ 1)
    (hg : |g ⬝ᵥ z-x i| ≤ 1) (r : Run) (ha : ∀ j, |normRow r.D (r.A j) ⬝ᵥ z-x j| ≤ 1) :
    let w := x-combo i r f g *ᵥ z
    ‖w‖ ≤ 1 ∧ |w i|+|gap f g ⬝ᵥ z| ≤ 1 := by
  dsimp only
  have hp : |(x - combo i r f g *ᵥ z) i|+|gap f g ⬝ᵥ z| ≤ 1 := by
    rw [Pi.sub_apply,mulVec,combo_self]
    exact pair_measure hf hg
  refine ⟨(norm_iff zero_le_one).mpr ?_,hp⟩
  intro j
  rcases cases i j with rfl|rfl
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans hp
  rw [Pi.sub_apply,mulVec,combo_other,abs_sub_comm]
  exact ha _

theorem remove_scale (D lam : ℝ) (H : Plant 2) (x y : Point) :
    (y-(-D*lam) • x) - H *ᵥ (D • x) = y-D • (H *ᵥ x - lam • x) := by
  rw [mulVec_smul,smul_sub,mul_smul,neg_smul];abel

