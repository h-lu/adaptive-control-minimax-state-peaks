module

public import PeakReview.Proofs.Projection

/-! Width lost to the new strip, without a nesting assumption on entire row sets. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {S T U : Set Point} {B C : Rows 2} {Y σ : ℝ}

def sweep (S : Set Point) (z : Point) (i : Fin 2) :=
  size S i* |z i|+size S (other i)* |z (other i)|

theorem fraction (hD : 0 < D) (B : Rows 2) (i) (z : Point) :
    sweep (B i) z i = D*(widths D B i i* |z i| + widths D B i (other i)* |z (other i)|) := by
  rw [sweep,mul_add,←mul_assoc,←mul_assoc D, width_mul hD,width_mul hD]

theorem ClosedRow.sweep_le (h : ClosedRow S) (hp : p ∈ S) (z : Point) (i) :
    |(p-center S) ⬝ᵥ z| ≤ sweep S z i := by
  apply (dot_le i _ _).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (h.bounds hp _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (h.bounds hp _) (abs_nonneg _))

theorem clip_edge (h : ClosedRow S) (h' : ClosedRow T) (hn : nested S T)
    (hu : ∀ p ∈ T, |Y-(p-center S) ⬝ᵥ z| ≤ 1) (i : Fin 2) :
    |Y| ≤ 1+sweep S z i-2*(size T i* |z i|) := by
  let σ := outwardUnit Y
  have hs : |σ|=1 := outward_abs _
  obtain ⟨p,hp,he⟩ := h.edge h' hn i (σ*z i)
  rw [abs_mul,hs,one_mul] at he
  have h₁ : σ*(Y-(p-center S) ⬝ᵥ z) ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_mul,hs,one_mul];exact hu _ hp)
  have h₂ : σ*((p (other i)-center S (other i))*z (other i)) ≤ size S (other i)* |z (other i)| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,hs,one_mul]
    have he := (h.shift_le h' hn (other i))
    have ht := h'.bounds hp (other i)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith [abs_sub_le (p (other i)) (center T (other i)) (center S (other i))]
  rw [mul_sub,show σ*Y=|Y| from outward_mul Y,dot i,Pi.sub_apply,Pi.sub_apply] at h₁
  unfold sweep
  linarith

theorem clip_both (h : ClosedRow S) (h' : ClosedRow T) (hn : nested S T)
    (hu : ∀ p ∈ T, |Y-(p-center S) ⬝ᵥ z| ≤ 1) (i : Fin 2) :
    |Y| ≤ 1+sweep S z i-2*max (size T i* |z i|) (size T (other i)* |z (other i)|) := by
  rcases max_choice (size T i* |z i|) (size T (other i)* |z (other i)|) with he|he
  · rw [he];exact clip_edge h h' hn hu i
  rw [he]
  have ht := clip_edge h h' hn hu (other i)
  rw [show sweep S z (other i) = sweep S z i by simp only [sweep,twice];ring] at ht
  exact ht

theorem balance_le (h' : ClosedRow T)
    (hu : ∀ p ∈ T, |Y-(p-center S) ⬝ᵥ z| ≤ 1) (i : Fin 2) :
    abs (size T i * |z i| - size T (other i) * |z (other i)|) ≤ 1 := by
  let y := Y-(center T-center S) ⬝ᵥ z
  have he (p) (hp : p ∈ T) : |y-(p-center T) ⬝ᵥ z| ≤ 1 := by
    rw [show y-(p-center T) ⬝ᵥ z = Y-(p-center S) ⬝ᵥ z by unfold y;simp only [sub_dotProduct];ring]
    exact hu _ hp
  have ht := clip_both h' h' (fun _ => Set.Subset.rfl) he i
  unfold sweep at ht
  rw [abs_le]
  constructor <;> linarith [abs_nonneg y,
    le_max_left (size T i* |z i|) (size T (other i)* |z (other i)|),
    le_max_right (size T i* |z i|) (size T (other i)* |z (other i)|)]

structure Band (D : ℝ) (B C : Rows 2) (x y : Point) : Prop where
  pos : 0 < D
  old : good D B
  new : good D C
  shrink : ∀ i, nested (B i) (C i)
  data : ∀ i, ∀ p ∈ C i, |y i-(p-center (B i)) ⬝ᵥ x| ≤ 1

theorem Band.clip (h : Band D B C x y) (i) :
    |y i| ≤ 1 + D*(widths D B i i* |x i| + widths D B i (other i)* |x (other i)|) -
      2*D*max (widths D C i i* |x i|) (widths D C i (other i)* |x (other i)|) := by
  have ht := clip_both (closed_row h.old i) (closed_row h.new i) (h.shrink i) (h.data i) i
  rw [←fraction h.pos,mul_assoc 2,mul_max_of_nonneg _ _ h.pos.le,←mul_assoc D,
    ←mul_assoc D,width_mul h.pos,width_mul h.pos]
  exact ht

theorem Band.balance (h : Band D B C x y) (i) :
    abs (widths D C i i * |x i| - widths D C i (other i) * |x (other i)|) ≤ 1/D := by
  rw [le_div_iff₀ h.pos,mul_comm,←abs_of_pos h.pos,←abs_mul]
  rw [abs_of_pos h.pos,mul_sub,←mul_assoc D,←mul_assoc D,width_mul h.pos,width_mul h.pos]
  exact balance_le (closed_row h.new i) (h.data i) i

