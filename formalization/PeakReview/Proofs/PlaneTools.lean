module

public import PeakReview.Proofs.FirstAlpha
public import PeakReview.Proofs.Observed

/-! Two coordinates and exact replay with a prescribed next row. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

theorem cases (i j : Fin 2) : i = j ∨ other i = j := by
  fin_cases i <;> fin_cases j <;> decide

@[simp] theorem ne_other (i : Fin 2) : i ≠ other i := by fin_cases i <;> decide
@[simp] theorem other_ne (i : Fin 2) : other i ≠ i := (ne_other i).symm
@[simp] theorem twice (i : Fin 2) : other (other i) = i := by fin_cases i <;> rfl

def pt (i : Fin 2) (s t : ℝ) : Point := fun j => if i=j then s else t

@[simp] theorem at_self (i : Fin 2) (s t : ℝ) : pt i s t i = s := ite_eq_left rfl
@[simp] theorem at_other (i : Fin 2) (s t : ℝ) : pt i s t (other i) = t := ite_eq_right (ne_other i)

theorem dot (i : Fin 2) (x y : Point) :
    x ⬝ᵥ y = x i*y i + x (other i)*y (other i) := by
  rw [dotProduct,Fin.sum_univ_two]
  fin_cases i
  · rfl
  exact add_comm _ _

theorem max_coord (x : Point) (i : Fin 2) (h : |x (other i)| ≤ |x i|) :
    ‖x‖ = |x i| := by
  refine le_antisymm ((norm_iff (abs_nonneg _)).mpr ?_) (abs_coord _ _)
  intro j
  rcases cases i j with rfl|rfl
  · exact le_rfl
  exact h

theorem update_first {F : Rows n} {v : Vec n} (hv : ‖v‖ ≤ 1) : update F 0 v = F := by
  ext i p
  simp [update,(norm_iff zero_le_one).mp hv i]

theorem first_rows {K : Policy n} {F : Rows n} {x : Vec n} (hx : ‖x-K [0]‖ ≤ 1) :
    rowsAt F K [0,x] = F := by
  rw [show [0,x] = [0] ++ [x] by rfl,rows_snoc _ _ (by simp),last_singleton,update_first hx]
  ext i p
  simp [rowsAt,past,posterior]

theorem second_rows (D : ℝ) (hx : ‖x-K [0]‖ ≤ 1) (y : Point) :
    rowsAt (prior 2 D) K [0,x,K [0,x]+y] = update (prior 2 D) x y := by
  rw [show [0,x,K [0,x]+y] = [0,x] ++ [K [0,x]+y] by rfl,rows_snoc _ _ (by simp),
    first_rows hx,add_sub_cancel_left]
  rfl

theorem row_replay_path {n : ℕ} {K : Policy n} {h : List (Vec n)} {i : Fin n} {a : Vec n}
    (hh : h.head? = some 0) (hf : populated (rowsAt (prior n D) K h))
    (ha : a ∈ rowsAt (prior n D) K h i) :
    ∃ (A : Plant n) (w : Noise n), fits (prior n D) A ∧ legal w ∧
      path K A w 0 (h.length-1) = h ∧ 1+|a ⬝ᵥ lastState h+K h i| ≤ ‖state K A w 0 h.length‖ := by
  obtain ⟨A,hA⟩ := exists_fits hf
  let B := A.updateRow i a
  have hB : fits (rowsAt (prior n D) K h) B := by
    intro j
    by_cases hji : j = i
    · subst j; rw [show B i = a from updateRow_self];exact ha
    rw [show B j = A j from updateRow_ne hji]
    exact hA j
  let v := B *ᵥ lastState h + K h
  let z := v + outer v
  have hn : h ≠ [] := by rintro rfl;contradiction
  have hB' : fits (rowsAt (prior n D) K (h ++ [z])) B := by
    rw [rows_snoc _ _ hn,fits_update]
    exact ⟨hB,by rw [show z - K h - B *ᵥ lastState h = outer v by dsimp [z,v];abel];exact outer_le _⟩
  obtain ⟨hB₀,w,hw,hz,_⟩ := fits_replay (x := 0) (by rw [List.head?_append_of_ne_nil _ hn,hh]) hB'
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at hz
  refine ⟨B,w,hB₀,hw,?_,?_⟩
  · rw [←path_take K B w 0 h.length (Nat.sub_le _ _),hz,Nat.sub_add_cancel
      (List.length_pos_iff.mpr hn),List.take_left]
  rw [state,hz,last_snoc]
  apply le_trans _ (abs_coord _ i)
  have hv : v i = a ⬝ᵥ lastState h + K h i := by
    change B i ⬝ᵥ _ + _ = _
    rw [show B i = a from updateRow_self]
  rw [show |z i| = |v i|+1 from outer_add v i,hv,add_comm]

theorem row_replay {n : ℕ} {K : Policy n} {h : List (Vec n)} {i : Fin n} {a : Vec n}
    (hh : h.head? = some 0) (hf : populated (rowsAt (prior n D) K h))
    (ha : a ∈ rowsAt (prior n D) K h i) :
    ∃ (A : Plant n) (w : Noise n), fits (prior n D) A ∧ legal w ∧
      1+|a ⬝ᵥ lastState h+K h i| ≤ ‖state K A w 0 h.length‖ := by
  obtain ⟨A,w,hA,hw,_,he⟩ := row_replay_path hh hf ha
  exact ⟨A,w,hA,hw,he⟩

