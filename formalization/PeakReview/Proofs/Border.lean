module

public import Statement

/-! A bordered determinant over an arbitrary commutative ring. No division by a determinant is required. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Augment

section Ring

variable {R : Type*}

def join (v : Fin n → R) (r : R) : Fin (n+1) → R := Fin.lastCases r v

@[simp] theorem join_last (v : Fin n → R) (r : R) : join v r (Fin.last n) = r :=
  Fin.lastCases_last

@[simp] theorem join_cast (v : Fin n → R) (r : R) (i : Fin n) : join v r i.castSucc = v i :=
  Fin.lastCases_castSucc _

def border (M : Matrix (Fin n) (Fin n) R) (v d : Fin n → R) (c : R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of (Fin.lastCases (join d c) (fun i => join (M i) (v i)))

variable (M : Matrix (Fin n) (Fin n) R) (v d : Fin n → R) (c : R)

@[simp] theorem cast_row (i : Fin n) : border M v d c i.castSucc = join (M i) (v i) := by
  ext j
  simp [border]

@[simp] theorem bottom : border M v d c (Fin.last n) = join d c := by
  ext j
  simp [border]

theorem change_col (w : Fin n → R) (b : R) :
    (border M v d c).updateCol (Fin.last n) (join w b) = border M w d b := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

variable [CommRing R]

theorem add_col (w : Fin n → R) (b : R) :
    (border M (v+w) d (c+b)).det = (border M v d c).det + (border M w d b).det := by
  have he : join (v+w) (c+b) = join v c + join w b := by
    ext i;cases i using Fin.lastCases <;> simp
  simpa only [←he,change_col] using
    Matrix.det_updateCol_add (border M v d c) (Fin.last n) (join v c) (join w b)

theorem smul_col (r : R) :
    (border M (r • v) d (r*c)).det = r * (border M v d c).det := by
  have he : join (r • v) (r*c) = r • join v c := by
    ext i;cases i using Fin.lastCases <;> simp
  simpa only [←he,change_col] using
    Matrix.det_updateCol_smul (border M v d c) (Fin.last n) r (join v c)

theorem empty_col :
    (border M 0 d c).det = c * M.det := by
  rw [Matrix.det_succ_column _ (Fin.last n),Fin.sum_univ_castSucc]
  have he : (border M 0 d c).submatrix Fin.castSucc Fin.castSucc = M := by
    ext; simp
  simp [Fin.succAbove_last,he,←two_mul,pow_mul]

theorem split_col : (border M v d c).det = (border M v d 0).det + c * M.det := by
  simpa only [empty_col,add_zero,zero_add] using add_col M v d 0 0 c

theorem image_zero :
    (border M (M *ᵥ v) d (d ⬝ᵥ v)).det = 0 := by
  let N := border M 0 d 0
  have he : (fun k => ∑ i, join v 0 i • N k i) = join (M *ᵥ v) (d ⬝ᵥ v) := by
    ext i
    cases i using Fin.lastCases <;>
      simp [N,Fin.sum_univ_castSucc,mulVec,dotProduct,mul_comm]
  have h := Matrix.det_updateCol_sum N (Fin.last n) (join v 0)
  rw [he,join_last,zero_smul] at h
  exact (congrArg Matrix.det (change_col M 0 d 0 (M *ᵥ v) (d ⬝ᵥ v))).symm.trans h

theorem add_image (z : Fin n → R) :
    (border M (v + M *ᵥ z) d (c + d ⬝ᵥ z)).det = (border M v d c).det := by
  rw [add_col,image_zero,add_zero]

end Ring

theorem bordered_eq (M : Plant n) (v d z : Vec n) :
    bordered M v d z = border M v d (-(d ⬝ᵥ z)) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [bordered]

theorem first_column (M : Plant n) (u d z : Vec n) :
    (bordered M (u-M *ᵥ z) d z).det = (border M u d 0).det := by
  rw [bordered_eq,←add_image _ _ _ _ z,neg_add_cancel,sub_add_cancel]

