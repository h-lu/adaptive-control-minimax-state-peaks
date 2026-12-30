module

public import PeakReview.Proofs.CoeffCorner

/-! Nested coordinate intervals and a sharp endpoint choice. -/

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

def size (S : Set Point) (i : Fin 2) := rad (evals S (axis i))

/-- Only inclusion of the coordinate projections is needed between observations. -/
def nested (S T : Set Point) := ∀ j, evals T (axis j) ⊆ evals S (axis j)

structure ClosedRow (S : Set Point) : Prop where
  pop : S.Nonempty
  compact : IsCompact S

theorem closed_row (h : good D B) (i) : ClosedRow (B i) := ⟨(h i).1,(h i).2.1⟩

theorem ClosedRow.bounds (h : ClosedRow S) (hp : p ∈ S) (i : Fin 2) :
    |p i-center S i| ≤ size S i := by
  rw [←dot_axis p i]
  exact mid_bound h.compact hp _

theorem ClosedRow.nonneg (h : ClosedRow S) (i) : 0 ≤ size S i := by
  obtain ⟨p,hp⟩ := h.pop
  exact (abs_nonneg _).trans (h.bounds hp i)

theorem ClosedRow.extrema (h : ClosedRow S) (i) :
    (∃ p ∈ S, p i = center S i+size S i) ∧ (∃ p ∈ S, p i = center S i-size S i) := by
  have hc := eval_compact h.compact (axis i)
  have hn := eval_ne h.pop (axis i)
  obtain ⟨p,hp,he⟩ := hc.sSup_mem hn
  obtain ⟨q,hq,hf⟩ := hc.sInf_mem hn
  change p ⬝ᵥ axis i = _ at he
  change q ⬝ᵥ axis i = _ at hf
  rw [dot_axis] at he hf
  refine ⟨⟨_,hp,?_⟩,⟨_,hq,?_⟩⟩ <;> rw [center,mid,size,rad] <;> linarith

theorem ClosedRow.shift_le (h : ClosedRow S) (h' : ClosedRow T) (hn : nested S T) (i) :
    |center T i-center S i|+size T i ≤ size S i := by
  have bound (p) (hp : p ∈ T) : |p i-center S i| ≤ size S i := by
    obtain ⟨q,hq,he⟩ := hn i (eval_mem hp (axis i))
    change q ⬝ᵥ axis i = p ⬝ᵥ axis i at he
    rw [dot_axis,dot_axis] at he
    rw [←he]
    exact h.bounds hq i
  obtain ⟨⟨p,hp,he⟩,⟨q,hq,hf⟩⟩ := h'.extrema i
  rw [←le_sub_iff_add_le,abs_le]
  constructor <;> linarith [(abs_le.mp (bound p hp)).2,(abs_le.mp (bound q hq)).1]

theorem ClosedRow.antitone (h : ClosedRow S) (h' : ClosedRow T) (hn : nested S T) (i) :
    size T i ≤ size S i :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (h.shift_le h' hn i)

theorem ClosedRow.edge (h : ClosedRow S) (h' : ClosedRow T) (hn : nested S T)
    (i) (r : ℝ) :
    ∃ p ∈ T, (p i - center S i)*r ≤ (size S i-2*size T i)* |r| := by
  obtain ⟨⟨p,hp,he⟩,⟨q,hq,hf⟩⟩ := h'.extrema i
  have hb := h.shift_le h' hn i
  rcases le_total r 0 with hr|hr
  · refine ⟨p,hp,?_⟩
    rw [abs_of_nonpos hr,mul_neg,←neg_mul]
    exact mul_le_mul_of_nonpos_right (by linarith [neg_le_abs (center T i-center S i)]) hr
  refine ⟨q,hq,?_⟩
  rw [abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (center T i-center S i)]) hr

theorem proj_bounds (h : good D B) (i j) : 0 ≤ size (B i) j ∧ size (B i) j ≤ D := by
  obtain ⟨hn,hc,_,hs⟩ := h i
  obtain ⟨u,d,hp,hm,he⟩ := (rad_greatest hn hc (axis j)).1
  have hb : |u j|+|d j| ≤ D := abs_pair.mp ⟨hs hp j,hs hm j⟩
  rw [size,he,dot_axis]
  exact ⟨abs_nonneg _,by linarith [abs_nonneg (u j)]⟩

theorem width_mul (hD : 0 < D) (B : Rows 2) (i j) :
    D*widths D B i j = size (B i) j := mul_div_cancel₀ _ hD.ne'

theorem width_bounds (hD : 0 < D) (h : good D B) (i j) :
    0 ≤ widths D B i j ∧ widths D B i j ≤ 1 := by
  obtain ⟨hl,hu⟩ := proj_bounds h i j
  exact ⟨div_nonneg hl hD.le,(div_le_one hD).mpr hu⟩

theorem width_anti (hD : 0 < D) (h : good D B) (h' : good D C) (hn : nested (B i) (C i)) (j) :
    widths D C i j ≤ widths D B i j :=
  div_le_div_of_nonneg_right ((closed_row h i).antitone (closed_row h' i) hn j) hD.le

