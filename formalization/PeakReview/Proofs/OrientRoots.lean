module

public import PeakReview.Proofs.Reverse
public import PeakReview.Proofs.TermBound

/-! Sign classes and magnitude limits for the forty-four initial real boxes. -/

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

theorem on_ray (v : Point) : ∃ b, onRay b v := by
  rcases le_total 0 (v 0) with hv|hv <;> rcases le_total 0 (v 1) with hw|hw
  · refine ⟨true,.inl ?_⟩
    ext i;fin_cases i <;> simp [abs_of_nonneg hv,abs_of_nonneg hw]
  · refine ⟨false,.inl ?_⟩
    ext i;fin_cases i <;> simp [abs_of_nonneg hv,abs_of_nonpos hw]
  · refine ⟨false,.inr ?_⟩
    ext i;fin_cases i <;> simp [abs_of_nonpos hv,abs_of_nonneg hw]
  refine ⟨true,.inr ?_⟩
  ext i;fin_cases i <;> simp [abs_of_nonpos hv,abs_of_nonpos hw]

theorem mix_signs : ∀ (d : Fin 3) (p q : Bool), ∃ i : Fin 12,
    i.val/4 = d.val ∧ posBit i.val 1 = p ∧ posBit i.val 0 = q := by decide

theorem term_signs : ∀ (d : Fin 4) (p q r : Bool), ∃ i : Fin 32,
    i.val/8 = d.val ∧ posBit i.val 2 = p ∧ posBit i.val 1 = q ∧ posBit i.val 0 = r := by decide

theorem norm_max (v : Point) : ‖v‖ = max |v 0| |v 1| := by
  have hp : 0 ≤ max |v 0| |v 1| := le_max_of_le_left (abs_nonneg _)
  refine le_antisymm ((norm_iff hp).mpr ?_) (max_le (abs_coord _ _) (abs_coord _ _))
  intro i;fin_cases i
  · exact le_max_left ..
  exact le_max_right ..

theorem inside (hn : 0 < N) (h : a ∈ Set.Icc (0:ℝ) 1) : magIn N (unitI N) a :=
  ⟨le_rfl,by simp only [unitI,Int.cast_zero];exact mul_nonneg (num hn).le h.1,
    mul_le_of_le_one_right (num hn).le h.2⟩

theorem ray_unit (hn : 0 < N) (hp : onRay pos z) (h : (N:ℝ)*‖z‖ ≤ k) :
    rayIn N ⟨unitI k,unitI k,pos⟩ z := by
  have aux (i) : magIn N (unitI k) |z i| :=
    ⟨le_rfl,by simp only [unitI,Int.cast_zero];exact mul_nonneg (num hn).le (abs_nonneg _),
      (mul_le_mul_of_nonneg_left (abs_coord _ i) (num hn).le).trans h⟩
  exact ⟨hp,aux _,aux _⟩

theorem unit_next (hn : 0 < N) (h : (N:ℝ)*‖z‖ ≤ k)
    (hy : ‖v‖ ≤ a+oneNorm z) (ha : (N:ℝ)*a ≤ m) :
    (N:ℝ)*‖v‖ ≤ ((m+2*k:ℤ):ℝ) := by
  have hh : oneNorm z ≤ 2*‖z‖ := by unfold oneNorm;linarith [abs_coord z 0,abs_coord z 1]
  push_cast
  linarith only [h,ha,mul_le_mul_of_nonneg_left (hy.trans (add_le_add_right hh _)) (num hn).le]

theorem entry_next (hn : 0 < N) (h : (N:ℝ)*‖z‖ ≤ k) (hy : ‖v‖ ≤ 1+oneNorm z) :
    (N:ℝ)*‖v‖ ≤ ((N+2*k:ℤ):ℝ) := unit_next hn h hy (by rw [mul_one])

