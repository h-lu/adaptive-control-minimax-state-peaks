module

public import PeakReview.Proofs.Files

/-! Coefficient storage retains the true rows, both recent strips and nested projections. -/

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

open Coeff

def short (step : Step) := (∀ m v, (step m v).z = v) ∧
  ∀ m v, (step m v).files = beforeSmall m v

theorem plain_short : short plainStep := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
theorem small_short (D : ℝ) : short (smallStep D) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem member_box {S : Set Point} (hc : IsCompact S) (hp : p ∈ S) (j : Fin 2) :
    sInf (evals S (axis j)) ≤ p j ∧ p j ≤ sSup (evals S (axis j)) := by
  rw [←dot_axis p j]
  exact eval_bounds hc hp _

theorem short.retains (h : short step) (ha : fits (prior 2 D) A) (hw : legal w) (t : ℕ) :
    fits (saved D step A w t) A := by
  induction t with
  | zero => rw [initial];exact ha
  | succ t ih =>
    intro i
    rw [saved,next,h.2]
    exact ⟨member_box (file_compact _) (ih i),next_strip h.1 hw _ _ t i,(ih i).2.1,blank_ok _⟩

theorem short.projects (h : short step) (ha : fits (prior 2 D) A) (hw : legal w) (t : ℕ) (i) :
    nested (saved D step A w t i) (saved D step A w (t+1) i) := by
  intro j
  have hn : (saved D step A w t i).Nonempty := ⟨_,h.retains ha hw t i⟩
  have hc : IsCompact (saved D step A w t i) := file_compact _
  have hv : Convex ℝ (saved D step A w t i) := file_convex _
  rw [eval_interval hn hc hv]
  rintro _ ⟨p,hp,rfl⟩
  dsimp only
  rw [dot_axis]
  rw [saved,next,h.2] at hp
  exact hp.1 j

theorem short.good (h : short step) (ha : fits (prior 2 D) A) (hw : legal w) (t : ℕ) :
    StatePeaks.good D (saved D step A w t) := by
  refine file_good (h.retains ha hw t) ?_
  change ∀ i, saved D step A w t i ⊆ box 2 D
  induction t with
  | zero => rw [initial];exact fun _ => Set.Subset.rfl
  | succ t ih =>
    intro i p hp j
    obtain ⟨q,hq,he⟩ := h.projects ha hw t i j (eval_mem hp (axis j))
    change q ⬝ᵥ axis j = p ⬝ᵥ axis j at he
    rw [dot_axis,dot_axis] at he
    rw [←he]
    exact ih i hq j

theorem short.files (h : short step) (D : ℝ) (A : Plant 2) (w : Noise 2) (t : ℕ) :
    (atStep D step A w (t+1)).files = beforeSmall (atStep D step A w t) (pos D step A w (t+1)) := by
  rw [next,h.2]

theorem short.latest (h : short step) (D : ℝ) (A : Plant 2) (w : Noise 2) (t : ℕ) (i) :
    ((atStep D step A w (t+1)).files i).first =
      seen (pos D step A w t) (pos D step A w (t+1) i-(atStep D step A w t).u i) := by
  rw [h.files]
  simp only [beforeSmall,stored_z h.1]

theorem short.strips (h : short step) (ht : k ∈ Set.Icc (t-1) t) (i)
    (hp : p ∈ saved D step A w (t+1) i) :
    |p ⬝ᵥ pos D step A w k-(pos D step A w (k+1)-(atStep D step A w k).u) i| ≤ 1 := by
  rw [Pi.sub_apply,←seen_iff,←h.latest]
  obtain ⟨hl,hr⟩ := ht
  rcases hr.eq_or_lt with rfl|hr
  · exact hp.2.1
  rw [show k+1=t by omega]
  rw [saved,h.files] at hp
  exact hp.2.2.1

