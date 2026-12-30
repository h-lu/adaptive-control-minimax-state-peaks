module

public import PeakReview.Proofs.TermRoute

/-! Three consecutive hulls and the actual surviving rows in one signed frame. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s a b c R q : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Rebase

open Blocks Store

variable {ε v f g : Point} {F H : Rows 2} {S T : Set Point} {r : Run} {k l t m : ℕ}

def active (r : Run) (k : ℕ) (i : Fin 2) (ε : Point) := axes i ε r.D (r.hull k (k+2))
def nextRows (r : Run) (k : ℕ) (i : Fin 2) (ε : Point) := axes i ε r.D (r.hull (k+1) (k+2))
def finalRows (r : Run) (k : ℕ) (i : Fin 2) (ε : Point) := axes i ε r.D (r.atTime (k+2)).F

theorem start_rows (hr : r.valid) (ht : t ≤ k) (hu : r.untilState t (k+3))
    (hw : (r.atTime (t-1)).phase = .waiting) (h : signs ε) (i : Fin 2) :
    ∃ S, good 1 S ∧ subsetRows (active r k i ε)
        (centeredCut S (frame i ε (r.Z k)) (frame i ε (r.x k)) 1) ∧
      (k = t → ‖r.Z k‖ ≤ r.D → S = prior 2 1 ∧
        active r k i ε = single (frame i ε (r.Z k)) (frame i ε (r.x k))) := by
  rcases ht.eq_or_lt with rfl|ht'
  · have hs := first_selection hr hu hw (by omega : t ≤ t+2) (Nat.lt_succ_self _) le_rfl
    refine ⟨prior 2 1,prior_good _ zero_le_one,?_,fun _ hz => ⟨rfl,?_⟩⟩
    · rw [prior_cut];exact (push_selection h i hs).2.1
    rw [active,axes,first_all hr hu hw (by omega) (by omega) le_rfl hz,push_single h]
  have hs := hull_run_cut hr hu (k := k-1) (l := k+2) (by omega) (by omega) (by omega) (by omega)
  have hf := normal_hull hr hu hw (k := k-1) (l := k+2) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_,axes_good (pos hr) h i hf,?_,by intro hk;omega⟩
  have he := axes_update i h hf (pos hr) (pos hr).le hs
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),div_self (pos hr).ne',one_smul,←scale] at he
  exact he

theorem next_cut (hr : r.valid) (ht : t ≤ k) (hu : r.untilState t (k+3))
    (hw : (r.atTime (t-1)).phase = .waiting) (h : signs ε) (i : Fin 2) :
    let R := frame i ε
    let q := 1/r.D
    good 1 (active r k i ε) ∧ good 1 (nextRows r k i ε) ∧
    subsetRows (nextRows r k i ε) (centeredCut (active r k i ε) (R (r.x k))
      (q • R (r.x (k+1))) q) ∧
    subsetRows (finalRows r k i ε) (centeredCut (nextRows r k i ε)
      (q • R (r.x (k+1))) (q^2 • R (r.x (k+2))) (q^2)) := by
  have ha := normal_hull hr hu hw ht (l := k+2) (by omega) (by omega) (by omega)
  have hb := normal_hull hr hu hw (k := k+1) (l := k+2) (by omega) (by omega) (by omega) (by omega)
  refine ⟨axes_good (pos hr) h i ha,axes_good (pos hr) h i hb,?_,?_⟩
  · have hs := hull_run_cut hr hu ht (l := k+2) (by omega) (by omega) (by omega)
    simpa only [one_smul,active,nextRows] using axes_update i h ha (pos hr) zero_le_one hs
  have hs := hull_run_cut hr hu (k := k+1) (l := k+2) (by omega) (by omega) (by omega) (by omega)
  have hs' : subsetRows (r.atTime (k+2)).F (update (r.hull (k+1) (k+2)) (r.x (k+1))
      (r.x (k+2)-predict (r.hull (k+1) (k+2)) (r.x (k+1)))) :=
    fun _ _ hp => hs _ (in_hull ⟨le_rfl,le_rfl⟩ hp)
  have he := axes_update i h hb (pos hr) (qrange hr).1.le hs'
  rw [show 1/r.D/r.D=(1/r.D)^2 by ring] at he
  exact he

