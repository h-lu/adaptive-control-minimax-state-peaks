module

public import PeakReview.Proofs.LastDirections

/-! The only disturbances needed are the first and last sign vectors. -/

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

def Wins (K : Policy n) (D v : ℝ) : Prop :=
  ∃ (A : Plant n) (w : Noise n), fits (prior n D) A ∧ legal w ∧
    (∀ s, 1 ≤ s → s < n → w s = 0) ∧ 1 + v ≤ ‖state K A w 0 (n+1)‖

variable {K : Policy n} {D a b δ : ℝ} {A : Op n n}

theorem Wins.mono (h : Wins K D b) (hab : a ≤ b) : Wins K D a := by
  obtain ⟨B,w,hb,hw,hz,hx⟩ := h
  exact ⟨B,w,hb,hw,hz,(add_le_add le_rfl hab).trans hx⟩

def opening (K : Policy n) : Noise n :=
  fun i => if i = 0 then outer (K [0]) else 0

theorem initial (hn : 1 ≤ n) (K : Policy n) :
    Stage K (opening K) 1 0 LinearIsometry.id ∧
    √(↑n.factorial : ℝ) ≤ score K (opening K) 1 0 LinearIsometry.id := by
  have hb : √(n:ℝ) ≤ radius K (opening K) 1 0 LinearIsometry.id := by
    rw [radius,pull_id,traj,first_step,show opening K 0 = outer (K [0]) from rfl]
    apply sqrt_le_iff.mpr
    rw [EuclideanSpace.real_norm_sq_eq]
    refine ⟨norm_nonneg _,?_⟩
    calc
      (n:ℝ) = ∑ _i : Fin n, (1:ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        change 1 ≤ ((K [0]+outer (K [0])) i)^2
        rw [←sq_abs,outer_add]
        nlinarith [abs_nonneg (K [0] i)]
  refine ⟨⟨?_,lt_of_lt_of_le (sqrt_pos.mpr (by exact_mod_cast hn)) hb⟩,?_⟩
  · intro i hi
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi),traj,state_zero,WithLp.toLp_zero,map_zero]
  · have he := factor_step hn
    rw [show dimFactor (n+1) = √(↑n.factorial : ℝ) from rfl] at he
    rw [he,score]
    exact mul_le_mul_of_nonneg_right hb (factor_positive _).le

theorem end_noise (hn : 1 ≤ n) {B : Plant n} (hb : fits (prior n D) B) (K : Policy n) :
    Wins K D ‖state K B (opening K) 0 (n+1)‖ := by
  let x := state K B (opening K) 0 (n+1)
  let w : Noise n := fun s => if s = n then outer x else opening K s
  obtain ⟨i,hi⟩ := norm_attained hn x
  refine ⟨B,w,hb,?_,?_,?_⟩
  · intro s
    unfold w opening
    split_ifs <;> first | exact outer_le _ | simp
  · intro s hs ht
    simp [w,ht.ne,opening,show s ≠ 0 by omega]
  have he : path K B w 0 n = path K B (opening K) 0 n :=
    path_noise_congr _ _ _ _ _ fun j hj => ite_eq_right hj.ne
  have hx : state K B w 0 (n+1) = x + outer x := by
    unfold x
    rw [state_succ,state_succ,state,state,he,show opening K n = 0 by
      simp [opening,show n ≠ 0 by omega],add_zero]
    simp [w,x,state_succ,opening,show n ≠ 0 by omega]
    rfl
  rw [hx,add_comm,←hi,←outer_add]
  exact abs_coord _ _

theorem terminal (hn : 1 ≤ n) {W : Frame n 1} (h : Stage K (opening K) n A W)
    (hp : 0 < δ) (ha : fits (prior n (D-δ)) (mat A)) :
    Wins K D (δ * score K (opening K) n A W) := by
  obtain ⟨v,_,hv,_,he,_⟩ := frame_cut (pull W (traj K (opening K) A n)) h.live
  let x := state K (mat A) (opening K) 0 (n+1)
  let q : Euclid n := WithLp.toLp 2 (outer x)
  have hq (i) : |q i| ≤ 1 := (outward_abs _).le
  have hB := plus_bound ha (shot_bound ((W.norm_map v).trans hv) hq) hp.le
    (show D-δ+δ*1 ≤ D by linarith)
  apply (end_noise hn hB K).mono
  let i : Fin n := ⟨0,hn⟩
  apply le_trans _ (abs_coord _ i)
  have hx := congrArg (fun z : Euclid n => z i) (h.effect he q δ)
  change state K _ _ 0 (n+1) i =
    x i + (δ*radius K (opening K) n A W) * outwardUnit (x i) at hx
  rw [hx,mul_comm _ (outwardUnit _),outward_add _ (mul_pos hp h.live).le,
      score,show dimFactor 1 = 1 by simp [dimFactor],mul_one]
  exact le_add_of_nonneg_left (abs_nonneg _)

