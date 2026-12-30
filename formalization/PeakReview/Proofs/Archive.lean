module

public import PeakReview.Proofs.HullRows
public import PeakReview.Proofs.Enclose

/-! Replacing a short sequence of stored sets by nested convex hulls, preserving all actions. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Store

variable {A : Plant 2} {w : Noise 2} {m : Memory} {f : Files} {B : Rows 2}
  {k l t : ℕ} {step : Step} {v : Point}

variable {F : ℕ → Rows 2} {X U : ℕ → Point}

structure Archive (F : ℕ → Rows 2) (X U : ℕ → Point) (A : Plant 2) (k l : ℕ) : Prop where
  fits : ∀ j ∈ Set.Icc k l, StatePeaks.fits (F j) A
  shape : ∀ j ∈ Set.Icc k l, ∀ i, IsCompact (F j i) ∧ Convex ℝ (F j i)
  command : ∀ j ∈ Set.Icc k l, U j = predict (F j) (X j)
  record : ∀ j ∈ Set.Ico k l, ∀ t ∈ Set.Icc (j+1) l, ∀ i, ∀ p ∈ F t i,
    p ⬝ᵥ X j ∈ evals (F j i) (X j) ∧ |p ⬝ᵥ X j - (X (j+1)-U j) i| ≤ 1

variable (h : Archive F X U A k l)

include h

theorem Archive.true_row (ht : t ∈ Set.Icc k l) : StatePeaks.fits (hull F t l) A :=
  fun i => hull_one ht.2 i (h.fits t ht i)

theorem Archive.shapes (ht : t ∈ Set.Icc k l) (i) :
    IsCompact (hull F t l i) ∧ Convex ℝ (hull F t l i) := by
  refine ⟨compact_finite_hull (Set.finite_Icc _ _) ?_,convex_convexHull ..⟩
  intro j hj
  have hj' : j ∈ Set.Icc k l := ⟨ht.1.trans hj.1,hj.2⟩
  exact ⟨⟨_,h.fits _ hj' i⟩,h.shape j hj' i⟩

theorem Archive.interval (ht : t ∈ Set.Icc k l) (i) :
    evals (hull F t l i) (X t) = evals (F t i) (X t) := by
  obtain ⟨hc,hv⟩ := h.shape _ ht i
  apply hull_axis ht.2 hc hv ⟨_,h.fits _ ht i⟩
  rintro j ⟨hj,hj'⟩ p hp
  rcases hj.eq_or_lt with rfl|hj
  · exact eval_mem hp _
  exact (h.record _ ⟨ht.1,hj.trans_le hj'⟩ _ ⟨hj,hj'⟩ i p hp).1

theorem Archive.action (ht : t ∈ Set.Icc k l) : U t = predict (hull F t l) (X t) := by
  rw [h.command t ht]
  ext i
  simp only [predict,h.interval ht]

theorem Archive.subset (ht : t ∈ Set.Ico k l) (i) :
    hull F (t+1) l i ⊆ update (hull F t l) (X t) (X (t+1)-U t) i := by
  have hv := (h.shapes ⟨ht.1,ht.2.le⟩ i).2
  refine hull_sub (hv.inter (strip_convex _ _ _)) ?_
  intro j hj p hp
  exact ⟨hull_mem ⟨(Nat.le_succ t).trans hj.1,hj.2⟩ hp,(h.record t ht j hj i p hp).2⟩

theorem Archive.block (ht : k ≤ t) (hl : t+2 ≤ l)
    (hp : ∀ j, ‖X (j+1)-(A *ᵥ X j + U j)‖ ≤ 1) :
    centerBlock (fun a => hull F (t+a) l) (fun a => X (t+a)) A := by
  have hj (a) (ha : a ≤ 2) : t+a ∈ Set.Icc k l := ⟨by omega,by omega⟩
  constructor
  · intro a ha
    refine ⟨h.true_row (hj a ha),h.shapes (hj a ha),?_⟩
    have he := hp (t+a)
    rw [h.action (hj a ha)] at he
    exact he
  intro a ha i
  have he := h.subset (t := t+a) ⟨by omega,by omega⟩ i
  rw [h.action (hj a ha.le)] at he
  exact he

omit h in
theorem span_enclosed (hf : fits B A) (hc : ∀ i, IsCompact (B i))
    (hb : ∀ i, ∃ c, ∀ p ∈ B i, p-c ∈ box 2 D) : spanBound D B := by
  intro i j
  obtain ⟨c,hc'⟩ := hb i
  obtain ⟨m,d,hp,hm,he⟩ := (rad_greatest ⟨_,hf i⟩ (hc i) (axis j)).1
  have h₁ := hc' _ hp j
  have h₂ := hc' _ hm j
  rw [Pi.sub_apply,Pi.add_apply,add_sub_right_comm] at h₁
  rw [Pi.sub_apply,Pi.sub_apply,sub_right_comm] at h₂
  rw [he,dot_axis]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (abs_pair.mp ⟨h₁,h₂⟩)

