module

public import PeakReview.Proofs.Pressure

/-! Choice of a fractional sign row, with equality conditions for the first input. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

def radius (D s t : ℝ) := 1+D*(s+t)
def F (D s t a : ℝ) := (1+a)*radius D s t-2*D*a^2*s

structure Feasible (D s t a : ℝ) : Prop where
  pos : 0 ≤ a
  top : a ≤ 1
  lower : 0 ≤ D*(a*s-t)
  upper : D*(a*s-t) ≤ 1

def allowance (D : ℝ) := min (2*D) (max (1-2*D) 0 / (3*D))

theorem allowance_nonneg (hD : 0 ≤ D) : 0 ≤ allowance D :=
  le_min (by positivity) (div_nonneg (le_max_right _ _) (by positivity))

def suitable (D s t a : ℝ) :=
  Feasible D s t a ∧ 2+2*D ≤ F D s t a ∧
    (F D s t a ≤ 2+2*D → t=1 ∧ s-1 ≤ allowance D)

theorem ratio_choice (hD : 1/2 ≤ D) (ht : 1 ≤ t) (hs : t ≤ s) :
    suitable D s t (t/s) := by
  have hp : 0 < s := by linarith
  have dp : 0 < D := by linarith
  have he : s*(F D s t (t/s)-(2+2*D)) =
      (s-1)*(D*s+D-1) + (t-1)*(1+D*(2*s-t-1)) := by
    unfold F radius
    field_simp
    ring
  have h1 : 0 ≤ 1+D*(2*s-t-1) := by
    linarith [mul_nonneg dp.le (show 0 ≤ 2*s-t-1 by linarith)]
  have h2 : (s-1)/2 ≤ D*s+D-1 := by nlinarith
  have h3 : (s-1)^2/2 ≤ s*(F D s t (t/s)-(2+2*D)) := by
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) h1,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ s-1 by linarith)]
  refine ⟨⟨by exact div_nonneg (by linarith) hp.le,(div_le_one hp).mpr hs,
    by simp [div_mul_cancel₀ _ hp.ne'],by simp [div_mul_cancel₀ _ hp.ne']⟩,?_,?_⟩
  · by_contra! h
    linarith [mul_neg_of_pos_of_neg hp (sub_neg.mpr h),sq_nonneg (s-1)]
  intro h
  have h4 := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)
  have h5 : s = 1 := by nlinarith
  exact ⟨by linarith,by rw [h5,sub_self]; exact allowance_nonneg dp.le⟩

theorem steep_choice (hD : 0 < D) (hD' : D < 1/2) (hs : 1 ≤ s)
    (hb : s+1 ≤ 2+2*D) (hg : 1+D < 3*D*s) : ∃ a, suitable D s 1 a := by
  have hs' : 1 < s := by nlinarith
  have hp : 0 < s := by linarith
  let δ := min ((s-1)/s) ((3*D*s-1-D)/(4*D*s))
  have hd : 0 < δ := lt_min (by exact div_pos (by linarith) hp)
    (div_pos (by linarith) (by positivity))
  have hd₁ : δ*s ≤ s-1 := (le_div_iff₀ hp).mp (min_le_left _ _)
  have hd₂ : δ*(4*D*s) ≤ 3*D*s-1-D :=
    (le_div_iff₀ (by positivity : 0 < 4*D*s)).mp (min_le_right _ _)
  have hf : 2+2*D < F D s 1 (1-δ) := by
    unfold F radius
    linarith [mul_pos hd (show 0 < 3*D*s-1-D - 2*δ*D*s by linarith)]
  refine ⟨1-δ,⟨?_,by linarith,?_,?_⟩,hf.le,fun h => (hf.not_ge h).elim⟩
  · nlinarith
  · exact mul_nonneg hD.le (by linarith)
  nlinarith [mul_pos hd hp,mul_le_mul_of_nonneg_left
    (show (1-δ)*s-1 ≤ 2*D by nlinarith) hD.le]

theorem alpha (hD : 0 < D) (ht : 1 ≤ t) (hs : t ≤ s) (hb : s+t ≤ 2+2*D) :
    ∃ a, suitable D s t a := by
  rcases le_or_gt (1/2) D with h|h
  · exact ⟨_,ratio_choice h ht hs⟩
  by_cases hc : t=1 ∧ 1+D < 3*D*s
  · obtain ⟨rfl,hg⟩ := hc
    exact steep_choice hD h hs hb hg
  have he : F D s t 1 = 2+2*D*t := by unfold F radius;ring
  refine ⟨1,⟨zero_le_one,le_rfl,by rw [one_mul];exact mul_nonneg hD.le (sub_nonneg.mpr hs),?_⟩,
    by rw [he];nlinarith,?_⟩
  · rw [one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (show s-t ≤ 2*D by linarith) hD.le]
  intro hf
  have ht' : t=1 := by nlinarith
  refine ⟨ht',le_min (by linarith) ((le_div_iff₀ (by positivity : 0 < 3*D)).mpr ?_)⟩
  exact le_trans (by linarith [le_of_not_gt (fun g => hc ⟨ht',g⟩)]) (le_max_left _ _)

