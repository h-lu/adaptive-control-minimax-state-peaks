module

public import PeakReview.Proofs.SmallRadius

/-! From rational coverage to both implementations of the small-radius controller. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D : ℝ} {x y z : Point} {i j : Fin 2} {K : Policy 2}

namespace Fire

open Store Coeff

variable {A : Plant 2} {w : Noise 2} {r u : Tape} {k l t : ℕ} {b : Bool}

def cover : Prop := (∃ k, verifyTree highNode k highRoot = true) ∧
  ∀ ext, ∃ k, verifyTree (lowNode ext) k (lowRoot ext) = true

theorem of_cover (h : cover) (D : ℝ) (b : Bool) : verified D b := by
  intro A w _ _ t i hp
  let p : Trial := ⟨makeTape D A w b false,t,i⟩
  rcases le_or_gt p.excess 0 with he|he
  · exact .inl he
  obtain ⟨hd,hh,hy⟩ := interval_of_coverage h.1 h.2 p ⟨hp.trace,hp.safe⟩ he
  exact .inr ⟨⟨hd,hh⟩,hy⟩

theorem after_of_cover (h : cover) : Claim.afterTrigger := by
  intro D hD hd A w ha hw b r u
  have hp := coupled hD hd ha hw b
  have hc := of_cover h D b A w ha hw
  refine ⟨fun j hq => ⟨(hp.prefix hc hq).safe j le_rfl,(hp.prefix_eq hq).2 j le_rfl⟩,?_⟩
  intro t i he
  exact ⟨(hp.first he).2.1,(hp.first he).2.2,fun _ hj => hp.later hc he hj⟩

theorem one_of_cover (h : cover) : Claim.oneCorrection := by
  intro D hl hd K
  have hD := threshold_pos.trans hl
  have ho := optimal hD.le (upper_corrected hD hd (of_cover h _ _))
  refine ⟨initial_action hD.le,ho.1,ho.2,?_⟩
  intro A w ha hw
  refine ⟨differences_once ha hw,?_⟩
  intro t i
  have hf := fits_path (corrected D) 0 ha hw t
  exact ⟨hf,corrected_eq (pop_of_fits hf) i⟩

theorem small_of_cover (h : cover) (hD : 0 ≤ D) (hd : D ≤ 4/3) :
    retained D (smallStep D) ∧ peak D (online D (smallStep D)) = ENNReal.ofReal (P D) := by
  refine ⟨fun _ _ ha hw => (small_short _).retains ha hw,?_⟩
  rcases hD.eq_or_lt with rfl|hD
  · exact zero_small
  exact (optimal hD.le (upper_small hD hd (of_cover h _ _))).2

theorem plain_of_cover (h : cover) (hD : 0 ≤ D) (hd : D ≤ threshold) :
    peak D (coefficient 2 D) = ENNReal.ofReal (P D) := by
  rcases hD.eq_or_lt with rfl|hD
  · exact zero_plain
  exact (optimal hD.le (upper_plain hD hd (of_cover h _ _))).2

