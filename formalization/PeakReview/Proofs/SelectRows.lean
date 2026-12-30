module

public import PeakReview.Proofs.SelectionStep

/-! Undo the stored translation on every selected row, recovering the normalized one-strip option exactly. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Blocks

open Store

variable {r : Run} {v z f p g : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool} {i j : Fin 2} {D : ℝ}

def remove (D : ℝ) (c : Point) (p : Point) := normRow D p-c

theorem remove_add (hD : 0 < D) (c p : Point) :
    remove D c (D • (c+p)) = p := by
  rw [remove,normRow,inv_smul_smul₀ hD.ne',add_sub_cancel_left]

theorem add_remove (hD : 0 < D) (c p : Point) :
    D • (c+remove D c p) = p := by rw [remove,add_sub_cancel,undo hD]

theorem remove_convex {S : Set Point} (hs : Convex ℝ S) (D : ℝ) (c : Point) :
    Convex ℝ (remove D c '' S) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb he
  refine ⟨_,hs hx hy ha hb he,?_⟩
  unfold remove normRow
  rw [smul_sub a,smul_sub b,sub_add_sub_comm,←add_smul,he,one_smul]
  module

def normal (r : Run) (t : ℕ) : Rows 2 :=
  fun i => remove r.D ((r.atTime t).G i) '' (r.atTime (t+1)).F i

theorem normal_eq (hr : r.valid) (t : ℕ) :
    (r.atTime (t+1)).F = physical r.D (r.atTime t).G (normal r t) := by
  funext i
  simp only [normal,physical,Set.image_image,add_remove (pos hr)]
  simp

theorem normal_sub (hr : r.valid) (hm : mode r t = .pick force) :
    subsetRows (normal r t) (single (r.D • r.x t) (r.x (t+1))) := by
  rintro i _ ⟨p,hp,rfl⟩
  rw [picked_eq hm] at hp
  obtain ⟨f,hf,rfl⟩ := (within hr (pick_prior hm) force i).2 hp
  rw [remove_add (pos hr)]
  exact hf

theorem normal_good (hr : r.valid) (hm : mode r t = .pick force) :
    good 1 (normal r t) := by
  intro i
  have hc := shapes hr (t+1) i
  refine ⟨Set.Nonempty.image _ ⟨_,retained hr _ _⟩,hc.1.image ?_,
    remove_convex hc.2 _ _,fun _ hp => (normal_sub hr hm i hp).1⟩
  unfold remove normRow;fun_prop

theorem normal_single (hr : r.valid) (hm : mode r t = .pick force) (hu : useSlice r t force i) :
    normal r t i = single (r.D • r.x t) (r.x (t+1)) i := by
  apply Set.Subset.antisymm (normal_sub hr hm i)
  intro p hp
  refine ⟨r.D • ((r.atTime t).G i+p),?_,remove_add (pos hr) _ _⟩
  rw [picked_eq hm,selected_choice hr (pick_prior hm),ite_eq_left hu]
  exact ⟨_,hp,rfl⟩

theorem selection (hr : r.valid) (hm : mode r t = .pick force) :
    StatePeaks.selected r.D (r.D • r.x t) (r.x (t+1)) (normal r t) :=
  ⟨normal_good hr hm,normal_sub hr hm,fun _ hu => normal_single hr hm (.inr hu)⟩

