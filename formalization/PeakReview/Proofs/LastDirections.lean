module

public import PeakReview.Proofs.GroupMove

/-! The singleton tail by a deterministic choice of each sign. -/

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

theorem choose_sign (a b : Euclid r) :
    ∃ s : ℝ, |s| = 1 ∧ ‖a‖^2 + ‖b‖^2 ≤ ‖a + s • b‖^2 := by
  let s := outwardUnit ⟪a,b⟫
  have hs : |s| = 1 := outward_abs _
  refine ⟨s,hs,?_⟩
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hs,one_mul]
  have he : s * ⟪a,b⟫ = |⟪a,b⟫| := outward_mul _
  rw [he]
  linarith [abs_nonneg ⟪a,b⟫]

theorem choose_cube (V : Op r n) (a : Euclid r) (c : ℝ) (s : Finset (Fin n)) :
    ∃ q : Euclid n, (∀ i, |q i| ≤ 1) ∧ (∀ i ∉ s, q i = 0) ∧
      ‖a‖^2 + c^2 * (∑ i ∈ s, ‖V (unit i)‖^2) ≤ ‖a+c • V q‖^2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp,by simp⟩
  | insert i s hi ih =>
    obtain ⟨q,hq,hz,hb⟩ := ih
    obtain ⟨e,he,ha⟩ := choose_sign (a+c • V q) (c • V (unit i))
    refine ⟨q+e • unit i,?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · subst j; simp [hz i hi,unit,he]
      · simpa [unit,h] using hq j
    · intro j hj
      obtain ⟨hne,hjs⟩ := not_or.mp (Finset.mem_insert.not.mp hj)
      simp [unit,hz j hjs,hne]
    · rw [Finset.sum_insert hi,map_add,map_smul,smul_add,smul_comm c e,←add_assoc]
      rw [norm_smul c,Real.norm_eq_abs,mul_pow,sq_abs] at ha
      linarith

theorem cube_gain (W : Frame n r) (x : Euclid n) (c : ℝ) :
    ∃ q : Euclid n, (∀ i, |q i| ≤ 1) ∧ c * √r ≤ ‖pull W (x+c • q)‖ := by
  obtain ⟨q,hq,_,hb⟩ := choose_cube (pull W) (pull W x) c Finset.univ
  refine ⟨q,hq,?_⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [map_add,map_smul,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  rw [frame_sum] at hb
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans hb

variable {K : Policy n} {w : Noise n} {A : Op n n} {t : ℕ} {d δ : ℝ}

theorem shot_bound {u q : Euclid n} (hu : ‖u‖ = 1) (hq : ∀ i, |q i| ≤ 1) :
    fits (prior n 1) (mat (shot u q)) := by
  intro i j
  rw [shot_entry,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((coord_le u j).trans_eq hu)).trans (hq i)

theorem single_gain {W : Frame n (r+1)} (h : Stage K w t A W)
    (hr : 1 ≤ r) (hp : 0 < δ) (ha : fits (prior n (d-δ)) (mat A)) :
    ∃ (B : Op n n) (Z : Frame n r), Stage K w (t+1) B Z ∧ fits (prior n d) (mat B) ∧
      δ * score K w t A W ≤ score K w (t+1) B Z := by
  have hb := mul_pos hp h.live
  obtain ⟨v,Y,hv,_,he,hy⟩ := frame_cut (pull W (traj K w A t)) h.live
  obtain ⟨q,hq,hg⟩ := cube_gain (W.comp Y) (traj K w A (t+1)) (δ * radius K w t A W)
  rw [←h.effect he] at hg
  have ht := lt_of_lt_of_le (mul_pos hb (sqrt_pos.mpr (by exact_mod_cast hr))) hg
  refine ⟨_,W.comp Y,h.advance hy q δ ht,plus_bound ha
    (shot_bound ((W.norm_map v).trans hv) hq) hp.le (by linarith),?_⟩
  unfold score
  rw [factor_step hr,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hg (factor_positive _).le

