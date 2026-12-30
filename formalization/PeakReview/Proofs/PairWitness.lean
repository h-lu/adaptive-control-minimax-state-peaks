module

public import PeakReview.Proofs.DirectedWitness

/-! At least one term in either orientation of the sum uses the selected axis. The other term is bounded by the original support. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


variable {R S p q a b r s : ℝ} {k j f l : ℤ} {pos : Bool}


variable {d : Bool} {y l' A₀ B₀ : ℤ}

theorem pair_cut {f g : Bool → ℤ} (h₀ : 0 ≤ I.lo)
    (hu : ∀ s, f s ≤ j) (hv : ∀ s, g s ≤ j) (hw : l ≤ l')
    (hm : supportsCut I K y l' (f pos)) (hn : supportsCut I K y l (g pos))
    (hk : k ≤ f d + g (!d)) :
    supportsCut I K y l (k-j) := by
  by_cases he : d = pos
  · subst d;exact hm.mono h₀ hw (by have := hv (!pos);omega)
  have he' : (!d) = pos := by cases d <;> cases pos <;> simp_all
  rw [he'] at hk
  exact hn.mono h₀ le_rfl (by have := hu d;omega)

def shiftF (u : E7.Last) := u.x.x.lo-u.S.q.hi+u.S.r
def shiftG (u : E7.Last) := u.x.y.lo-u.S.q.hi
def baseF (u : E7.Last) := u.F₃-u.two.rawF
def baseG (u : E7.Last) := u.G₃-u.two.second

namespace Small
variable (h : Small i c t u)
include h

theorem line_G (d : Bool) : supportsCut (coord d u.x) (coord d u.S.w.v) u.yhi (shiftG u) (baseG u) := by
  have hi := (h.viewX.coord (d := d)).1
  have hu (s) : u.second s ≤ u.two.second := line_base h.L0 le_rfl
  have ht : supportsCut (coord d u.x) (coord d u.S.w.v) u.yhi (shiftG u)
      (u.second (turn d u.x u.S.w.v)) :=
    use_line h.viewX h.viewV h.measuredY.2.1 le_rfl le_rfl
  exact pair_cut (d := true) hi hu hu le_rfl ht ht (min_le_right ..)

theorem line_F (d : Bool) : supportsCut (coord d u.x) (coord d u.S.w.v) u.yhi (shiftF u) (baseF u) := by
  have hi := (h.viewX.coord (d := d)).1
  have hu (s) : u.star s ≤ u.two.rawF :=
    line_base h.U0 ((star_cut _).trans h.star_le)
  have hv (s) : u.free s ≤ u.two.rawF := line_base h.U0 (first_cut _)
  have hw : shiftF u ≤ u.x.x.lo-u.S.q.hi+3*u.S.r/2 := by
    have := h.projV.1
    unfold shiftF;omega
  have ht : supportsCut (coord d u.x) (coord d u.S.w.v) u.yhi
      (u.x.x.lo-u.S.q.hi+3*u.S.r/2) (u.star (turn d u.x u.S.w.v)) :=
    use_line h.viewX h.viewV h.measuredY.2.1 (sub_le_self _ (Int.ediv_nonneg h.actA.lo (by decide)))
      (sub_le_self _ (Int.ediv_nonneg h.actB.lo (by decide)))
  have ht' : supportsCut (coord d u.x) (coord d u.S.w.v) u.yhi (shiftF u)
      (u.free (turn d u.x u.S.w.v)) :=
    use_line h.viewX h.viewV h.measuredY.2.1 le_rfl le_rfl
  have he : u.F₃ ≤ max (u.star true+u.free false) (u.star false+u.free true) := min_le_right ..
  rcases le_max_iff.mp he with hs|hs
  · exact pair_cut (d := true) hi hu hv hw ht ht' hs
  exact pair_cut (d := false) hi hu hv hw ht ht' hs

