module

public import PeakReview.Proofs.AffineRad
public import PeakReview.Proofs.ToProbe

/-! Permute the ambiguous coordinate into the first position and sign both axes. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s a b c R q : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Rebase

open Blocks Store

variable {ε v f g : Point} {F H : Rows 2} {S T : Set Point} {r : Run} {k l t m : ℕ}

def perm (i : Fin 2) := ![i,other i]

@[simp] theorem perm_zero (i) : perm i 0 = i := rfl
@[simp] theorem perm_one (i) : perm i 1 = other i := rfl
@[simp] theorem perm_twice (i j) : perm i (perm i j) = j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem frame_at (i : Fin 2) (ε x : Point) (j) : frame i ε x j = ε j * x (perm i j) := by
  fin_cases j <;> rfl

theorem abs_at (h : signs ε) (i : Fin 2) (x : Point) (j) :
    |frame i ε x j| = |x (perm i j)| := by rw [frame_at,abs_mul,h j,one_mul]

theorem sup (h : signs ε) (i : Fin 2) (x : Point) : ‖frame i ε x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (norm_iff (norm_nonneg _)).mpr (fun j => (abs_at h _ _ _).le.trans (abs_coord _ _))
  exact (norm_iff (norm_nonneg _)).mpr fun j => by
    simpa only [abs_at h,perm_twice] using abs_coord (frame i ε x) (perm i j)

theorem sum (h : signs ε) (i : Fin 2) (x : Point) : oneNorm (frame i ε x) = oneNorm x := by
  rw [Gain.sum_abs x i,oneNorm,abs_at h,abs_at h];rfl

theorem wait (h : signs ε) (i : Fin 2) : waitTest D (frame i ε z) (frame i ε v) ↔ waitTest D z v := by
  simp only [waitTest,sup h,sum h]

theorem inner (h : signs ε) (i : Fin 2) (x y : Point) :
    frame i ε x ⬝ᵥ frame i ε y = x ⬝ᵥ y := by
  have he (j) : frame i ε x j * frame i ε y j = x (perm i j) * y (perm i j) := by
    rw [frame_at,frame_at,mul_mul_mul_comm,signed_sq h,one_mul]
  rw [dotProduct,Fin.sum_univ_two,he,he,dot i]
  rfl

theorem linear (i : Fin 2) (ε x y : Point) (a b : ℝ) :
    frame i ε (a • x + b • y) = a • frame i ε x + b • frame i ε y := by
  funext j
  simp only [frame_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem scale (i : Fin 2) (ε x : Point) (a : ℝ) :
    frame i ε (a • x) = a • frame i ε x := by
  funext j;simp only [frame_at,Pi.smul_apply,smul_eq_mul];ring

theorem inverse (h : signs ε) (i : Fin 2) (y : Point) :
    ∃ x, frame i ε x = y := by
  refine ⟨fun k => ε (perm i k) * y (perm i k),?_⟩
  funext j
  rw [frame_at,perm_twice,←mul_assoc,signed_sq h,one_mul]

theorem orient (i : Fin 2) (d : Point) :
    ∃ ε a b, signs ε ∧ 0 ≤ a ∧ 0 ≤ b ∧ frame i ε d = planePair a b := by
  let ε : Point := ![StatePeaks.sign (d i),-StatePeaks.sign (d (other i))]
  refine ⟨ε,|d i|,|d (other i)|,?_,abs_nonneg _,abs_nonneg _,?_⟩
  · intro j
    fin_cases j <;> simp [ε,sign_abs]
  rw [frame,planePair]
  change ![outwardUnit _ * d i,-outwardUnit _ * d (other i)] = _
  rw [outward_mul,neg_mul,outward_mul]

