module

public import PeakReview.Proofs.MinorGain
public import PeakReview.Proofs.Midpoint

/-! Keeping a translated pair of opposite cofactor rows inside a three-dimensional cube. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Three

variable {q R : ℝ} {u : Vec 3}

theorem triple_abs {a b c M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M)
    (h : a+b+c=0) : |a|+|b|+|c| ≤ 2*M := by
  rw [abs_le] at ha hb hc
  simp only [abs_eq_max_neg,← max_add_add_right,←max_add_add_left,max_le_iff]
  repeat' constructor
  all_goals linarith

theorem weighted_slack {s d : Vec 3} (hs : ∀ i, 0 ≤ s i) (hd : d ∈ box 3 1)
    (ho : d ⬝ᵥ s = 0) :
    (∑ i, s i) - 2*‖s‖ ≤ (fun i => 1-|d i|) ⬝ᵥ s := by
  have hb (i) : |d i * s i| ≤ ‖s‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hd i)).trans (abs_coord _ _)
  rw [dotProduct,Fin.sum_univ_three] at ho
  have h := triple_abs (hb 0) (hb 1) (hb 2) ho
  simp only [abs_mul,abs_of_nonneg (hs _)] at h
  rw [Fin.sum_univ_three,dotProduct,Fin.sum_univ_three]
  linarith

theorem translated_normal {s d : Vec 3} {b : ℝ} (hs : ∀ i, 0 ≤ s i)
    (hd : d ∈ box 3 1) (ho : d ⬝ᵥ s = 0)
    (hb : b = 0 ∨ 0 ≤ b ∧ b ≤ (∑ i, s i) - 2*‖s‖) :
    d ∈ halfDiff (fiber (box 3 1) s (-b)) := by
  by_cases h : b=0
  · rw [h,neg_zero]
    exact symmetric_fiber hd (neg_box hd) ho
  obtain ⟨hb,hb'⟩ := hb.resolve_left h
  let m : Vec 3 := fun i => 1 - |d i|
  have hmb : b ≤ m ⬝ᵥ s := hb'.trans (weighted_slack hs hd ho)
  have hm : 0 < m ⬝ᵥ s := (lt_of_le_of_ne hb (Ne.symm h)).trans_le hmb
  let a := -b / (m ⬝ᵥ s)
  have ha : |a| ≤ 1 := by
    rw [show a = _ from rfl,abs_div,abs_of_pos hm,abs_neg,abs_of_nonneg hb,div_le_one hm]
    exact hmb
  have he (i) : |(a • m + d) i| ≤ 1 ∧ |(a • m - d) i| ≤ 1 := by
    apply abs_pair.mpr
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (show 0 ≤ m i from sub_nonneg.mpr (hd i))]
    exact (add_le_add_left (mul_le_of_le_one_left (sub_nonneg.mpr (hd i)) ha) _).trans_eq
      (sub_add_cancel 1 _)
  exact fiber_pair (p := a • m) (fun i => (he i).1) (fun i => (he i).2)
    (by rw [smul_dotProduct,smul_eq_mul];exact div_mul_cancel₀ _ hm.ne') ho

theorem grow3 {s z : Vec 3} {b : ℝ} (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hp : 0 < ‖s‖)
    (hb : b = 0 ∨ 0 ≤ b ∧ b ≤ (∑ i, s i) - 2*‖s‖)
    (hm : 0 < s 0*z 1 - s 1*z 0)
    (he : R ≤ (s 0*z 1-s 1*z 0) / ‖s‖ + q*q) :
    force q R 1 (q*q) (exactRows (prior 3 1) s ![-b,∑ i, s i,0]) z := by
  obtain ⟨d,p,hd,hp,ho,hz,ho',hl⟩ := pair3 s z hp hm
  let F := exactRows (prior 3 1) s ![-b,∑ i, s i,0]
  have h1 : d ∈ halfDiff (F 0) := translated_normal hs ((norm_iff zero_le_one).mp hd.le) ho hb
  have h2 : p ∈ halfDiff (F 2) := symmetric_fiber hp (neg_box hp) ho'
  have hf : populated F := by
    intro i
    fin_cases i
    · obtain ⟨a,ha,_⟩ := h1;exact ⟨a,ha⟩
    · refine ⟨1,ones_box _,?_⟩
      change (1 : Vec 3) ⬝ᵥ s = ∑ i, s i
      simp [dotProduct]
    obtain ⟨a,ha,_⟩ := h2;exact ⟨a,ha⟩
  exact last_one (mul_pos hq hq).le hf h1 hz (by decide) h2
    (he.trans (add_le_add hl (le_mul_of_one_le_right (by positivity) (mass_one d hd (by decide)))))

