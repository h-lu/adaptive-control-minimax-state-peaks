module

public import PeakReview.Proofs.BlockChoice
public import PeakReview.Proofs.Assign

/-! An active residual and all earlier regressors under the current partial operator. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

open MeasureTheory Set Real ProbabilityTheory Module
open scoped RealInnerProductSpace
namespace Completion

variable {m k r : ℕ}

def traj (K : Policy n) (w : Noise n) (A : Op n n) (t : ℕ) : Euclid n :=
  WithLp.toLp 2 (state K (mat A) w 0 t)

def radius (K : Policy n) (w : Noise n) (t : ℕ) (A : Op n n) (W : Frame n r) :=
  ‖pull W (traj K w A t)‖

structure Stage (K : Policy n) (w : Noise n) (t : ℕ) (A : Op n n) (W : Frame n r) : Prop where
  past : ∀ i < t, pull W (traj K w A i) = 0
  live : 0 < radius K w t A W

variable {A B : Op n n} {K : Policy n} {w : Noise n} {t : ℕ}
    {W : Frame n m} {v : Euclid m} {Y : Frame m r}

theorem history {i : ℕ} (hi : i ≤ t) (hb : ∀ j < t, B (traj K w A j) = 0) :
    path K (mat (A+B)) w 0 i = path K (mat A) w 0 i := by
  apply path_preserved _ (by intros;rfl)
  intro j hj
  apply WithLp.toLp_injective 2
  rw [mat_mul,mat_mul,LinearMap.add_apply]
  exact (congrArg (A (traj K w A j) + ·) (hb j (hj.trans_le hi))).trans (add_zero _)

theorem unchanged {i : ℕ} (hi : i ≤ t) (hb : ∀ j < t, B (traj K w A j) = 0) :
    traj K w (A+B) i = traj K w A i := by
  rw [traj,traj,state,state,history hi hb]

theorem next_flow (hb : ∀ j < t, B (traj K w A j) = 0) :
    traj K w (A+B) (t+1) = traj K w A (t+1) + B (traj K w A t) := by
  unfold traj
  rw [state_succ,state_succ,history le_rfl hb]
  have he : state K (mat (A+B)) w 0 t = state K (mat A) w 0 t :=
    congrArg lastState (history le_rfl hb)
  rw [he]
  simp only [WithLp.toLp_add,mat_mul,LinearMap.add_apply]
  abel

theorem Stage.fill (h : Stage K w t A W) (U : Frame n k) (c : ℝ) (z : Euclid (k*m)) :
    let A' := A + c • blockOp U W z
    Stage K w t A' W ∧ radius K w t A' W = radius K w t A W := by
  intro A'
  have hb (j) (hj : j < t) : (c • blockOp U W z) (traj K w A j) = 0 := by
    rw [LinearMap.smul_apply,blockOp,spread_apply,h.past _ hj,map_zero,map_zero,smul_zero]
  have he : radius K w t A' W = radius K w t A W := by
    unfold radius A';rw [unchanged le_rfl hb]
  refine ⟨⟨?_,h.live.trans_eq he.symm⟩,he⟩
  intro i hi
  rw [show A' = A+_ from rfl,unchanged hi.le hb,h.past i hi]

theorem Stage.kills (h : Stage K w t A W) (v : Euclid m) (q : Euclid n) (c : ℝ)
    (j : ℕ) (hj : j < t) : (c • shot (W v) q) (traj K w A j) = 0 := by
  rw [LinearMap.smul_apply,shot_apply,←pull_r,h.past _ hj,inner_zero_right,zero_smul,smul_zero]

theorem Stage.effect (h : Stage K w t A W)
    (hv : ⟪v,pull W (traj K w A t)⟫ = radius K w t A W) (q : Euclid n) (c : ℝ) :
    traj K w (A+c • shot (W v) q) (t+1) =
      traj K w A (t+1) + (c*radius K w t A W) • q := by
  rw [next_flow (h.kills v q c),LinearMap.smul_apply,shot_apply,←pull_r,hv,mul_smul]

theorem Stage.advance (h : Stage K w t A W)
    (hy : pull Y (pull W (traj K w A t)) = 0) (q : Euclid n) (c : ℝ)
    (hp : 0 < radius K w (t+1) (A+c • shot (W v) q) (W.comp Y)) :
    Stage K w (t+1) (A+c • shot (W v) q) (W.comp Y) := by
  refine ⟨?_,hp⟩
  intro i hi
  rw [unchanged (Nat.le_of_lt_succ hi) (h.kills v q c),pull_comp,LinearMap.comp_apply]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
  · exact e ▸ hy
  rw [h.past _ e,map_zero]

