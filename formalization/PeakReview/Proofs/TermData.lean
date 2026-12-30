module

public import PeakReview.Proofs.Directed
public import PeakReview.Proofs.MixUse

/-! The same actual pair and the other row in each of the two centered cuts. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p : Point} {i j : Fin 2} {K : Policy 2}

namespace Terminal

open Cuts

variable {h : Later} {d : ℕ} {I : Family} {q g e m w σ : ℝ} {L f v δ : Point} {S : Set Point} {F : Rows 2}

structure Data (d : ℕ) (h : Later) : Prop where
  qrange : 1/4 ≤ h.q ∧ h.q ≤ 3/4
  x : h.q ≤ ‖h.x‖
  a : 0 ≤ h.a
  b : 0 ≤ h.b
  start : good 1 h.start
  active : good 1 h.active
  next : good 1 h.next
  first : subsetRows h.active (centeredCut h.start h.z h.v 1)
  second : subsetRows h.next (centeredCut h.active h.v h.x h.q)
  single : d ≠ 2 → h.start = prior 2 1 ∧ h.active = StatePeaks.single h.z h.v
  pair : pairIn (h.next 0) h.p h.dir
  member : h.l ∈ h.next 1
  s : h.s ≤ h.q^2
  lower : opposite (h.next 0) h.x h.p h.u
  upper : opposite (h.next 1) h.x h.l h.k

theorem data (ht : termDomain d h) : Data d h := by
  obtain ⟨hr,hx,ha,hb,hs,hc,hn,hf,hv,hz,hp,hl,hh,hu,hk⟩ := ht
  refine ⟨?_,hx,ha,hb,hs,hc,hn,hf,hv,hz,hp,hl,hh,hu,hk⟩
  rcases hr with hh|hh|hh|hh
  · constructor <;> linarith [hh.2.1.1,hh.2.1.2]
  · constructor <;> linarith [hh.2.1.1,hh.2.1.2]
  · constructor <;> linarith [hh.2.1.1,hh.2.1.2]
  constructor <;> linarith [hh.2.1,hh.2.2.1]

theorem zero_pair (hp : p ∈ S) : pairIn S p 0 := by simp [pairIn,hp]

namespace Data

variable (H : Data d h)

include H

theorem qpos : 0 < h.q := by linarith [H.qrange.1]
theorem cut2 : pairIn (centeredCut h.active h.v h.x h.q 0) h.p h.dir :=
  moved H.pair (H.second _)
theorem activePair : pairIn (h.active 0) h.p h.dir := (cut_pair H.cut2).1
theorem cut1 : pairIn (centeredCut h.start h.z h.v 1 0) h.p h.dir :=
  moved H.activePair (H.first _)
theorem startPair : pairIn (h.start 0) h.p h.dir := (cut_pair H.cut1).1
theorem center : h.p ∈ h.next 0 := midpoint (H.next _).2.2.1 H.pair
theorem single_l : h.l ∈ h.active 1 := (H.second _ H.member).1
theorem active_sub (i) : h.next i ⊆ h.active i := fun _ hp => (H.second i hp).1
theorem start_sub (i) : h.active i ⊆ h.start i := fun _ hp => (H.first i hp).1
theorem g1 : h.g ≤ 1 := cut_radius H.cut1
theorem rq : h.r ≤ h.q := cut_radius H.cut2
theorem dir_bound (j) : |h.p j|+|h.dir j| ≤ 1 := pair_cap H.pair (H.next _).2.2.2 j
theorem a1 : h.a ≤ 1 := by
  have he := H.dir_bound 0
  rw [Later.dir,Slab.dir_first H.a] at he
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans he
theorem b1 : h.b ≤ 1 := by
  have he := H.dir_bound 1
  rw [Later.dir,Slab.dir_other _ H.b] at he
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans he
theorem f_bound : |dev h.next 0 h.p h.x| ≤ h.F-h.s/2 := deviation H.next H.pair H.lower
theorem g_bound : |dev h.next 1 h.l h.x| ≤ h.G := by
  simpa only [zero_dotProduct,abs_zero,zero_div,sub_zero,Later.G] using
    deviation H.next (zero_pair H.member) H.upper
theorem fs : h.s/2 ≤ h.F := sub_nonneg.mp ((abs_nonneg _).trans H.f_bound)
theorem single_tight (hd : d ≠ 2) :
    h.p ∈ sliced h.z (h.v 0) (1-h.a) (1-h.b) (1-h.g) := by
  have hp := H.activePair
  rw [(H.single hd).2] at hp
  exact Slab.tightened H.a H.b hp

