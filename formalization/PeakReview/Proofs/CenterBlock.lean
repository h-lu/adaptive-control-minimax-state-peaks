module

public import PeakReview.Proofs.TwoRows

/-! Reducing a three-transition block to a surviving pair and one other row. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Reflect

variable {q v e f : Point} {X Y m l r k α β g h : ℝ}

variable {S T U : Set Point} {M : Plant 2} {w o : Point}

variable {F : ℕ → Rows 2} {A : Plant 2} {Z : ℕ → Point}

structure Chain (D : ℝ) (F : ℕ → Rows 2) (z x y : Point) : Prop where
  span : spanBound D (F 0)
  start : ∀ i, Sheet (F 0 i) (F 1 i) z (x i)
  next : ∀ i, Sheet (F 1 i) (F 2 i) x (y i)

theorem block_sheet (h : centerBlock F Z A) {l : ℕ} (hl : l < 2) (i : Fin 2) :
    Sheet (F l i) (F (l+1) i) (Z l) (Z (l+1) i) := by
  have hs := (h.1 _ hl.le).2.1 i
  refine ⟨hs.1,hs.2,fun _ hp => (h.2 _ hl i hp).1,?_⟩
  intro p hp
  have hr := (h.2 _ hl i hp).2
  rw [abs_sub_comm,Pi.sub_apply,predict,sub_neg_eq_add] at hr
  exact hr

theorem block_chain (h : centerBlock F Z A) (hs : spanBound D (F 0)) :
    Chain D F (Z 0) (Z 1) (Z 2) :=
  ⟨hs,block_sheet h (by decide : 0<2),block_sheet h (by decide : 1<2)⟩

theorem block_end (h : centerBlock F Z A) (hr : 0 ≤ R)
    (hb : ∀ i p d q, p+d ∈ F 2 i → p-d ∈ F 2 i → q ∈ F 2 (other i) →
      |d ⬝ᵥ Z 2| ≤ R-1) : ‖Z 3‖ ≤ R := by
  obtain ⟨ha,hc,hw⟩ := h.1 2 le_rfl
  rw [norm_iff hr]
  intro i
  have hm := mid_bound (hc i).1 (ha i) (Z 2)
  obtain ⟨p,d,hp,hd,he⟩ := (rad_greatest ⟨_,ha i⟩ (hc i).1 (Z 2)).1
  rw [he] at hm
  have hr' := (norm_iff zero_le_one).mp hw i
  change |Z 3 i - (A i ⬝ᵥ Z 2 + -mid (evals (F 2 i) (Z 2)))| ≤ 1 at hr'
  rw [←sub_eq_add_neg] at hr'
  have hs := (abs_sub_abs_le_abs_sub _ _).trans hr'
  linarith [hb i _ _ _ hp hd (ha (other i))]

theorem span_pair {B : Rows 2} (hs : spanBound D B) (hc : IsCompact (B i))
    (hp : p+d ∈ B i) (hm : p-d ∈ B i) : d ∈ box 2 D := by
  intro j
  rw [←dot_axis d j]
  exact ((rad_greatest ⟨_,hp⟩ hc _).2 ⟨p,d,hp,hm,rfl⟩).trans (hs i j)

theorem Chain.pair (h : Chain D F z x y)
    (hp : p+d ∈ F 2 i) (hm : p-d ∈ F 2 i) : d ∈ box 2 D :=
  span_pair h.span (h.start i).compact ((h.start i).prior ((h.next i).prior hp))
    ((h.start i).prior ((h.next i).prior hm))

theorem Chain.half_box (h : Chain D F z x y)
    (hp : p ∈ F 1 i) (hu : u ∈ F 1 i) : half p u ∈ box 2 D :=
  span_pair (p := (1/2 : ℝ) • (p+u)) h.span (h.start i).compact
    ((h.start i).prior (by rw [show (1/2 : ℝ) • (p+u)+half p u=p by unfold half;module];exact hp))
    ((h.start i).prior (by rw [show (1/2 : ℝ) • (p+u)-half p u=u by unfold half;module];exact hu))

theorem Chain.move (h : Chain D F z x y) (hb : parallelBox M (F 0))
    (hp : p+d ∈ F 2 i) (hm : p-d ∈ F 2 i) (hq : q ∈ F 2 (other i))
    (hu : u ∈ F 1 i) (hv : v ∈ F 1 (other i)) :
    |cross (half q v) d * x i - cross (half p u) d * x (other i)| ≤ 3* |M.det| ∧
    |cross (half q v) d * x i| ≤ 3* |M.det| := by
  obtain ⟨o,ho⟩ := hb.2 i
  obtain ⟨w,hw⟩ := hb.2 (other i)
  exact two_rows (h.start i) (h.start (other i)) ho hw
    ((h.next i).prior hp) ((h.next i).prior hm) hu ((h.next _).prior hq) hv

