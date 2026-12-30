module

public import PeakReview.Proofs.TwinGap

/-! Reserve a third row and use two coefficients of the normal for the projected gain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

variable {d p : Vec 4} {F : Rows 4}

theorem two_free (hq : 0 < q) (hf : populated F)
    (hd : ∀ i, i ≠ k → d ∈ halfDiff (F i)) (ho : d ⬝ᵥ v = 0)
    (hp : ∀ i, i ≠ k → p ∈ halfDiff (F i))
    (hjk : j ≠ k) (hlk : l ≠ k) (hjl : j ≠ l)
    (hm : 1 ≤ |d j| + |d l|) (he : 16+q+q*q ≤ (|d j| + |d l|) * |p ⬝ᵥ v|) :
    force q (target q) 1 (q*q*q) F v := by
  obtain ⟨i,hi⟩ := Attack.outside (r := ![k,j,l]) (by decide : 3 < 4)
  have hmass : 1 ≤ mass d := hm.trans (Attack.two_coords _ hjl.symm)
  exact last_double (by positivity) hf (hd i (hi 0).symm) ho (hi 1).symm (hi 2).symm hjl
    (hp _ hjk) (hp _ hlk)
    (add_le_add he (le_mul_of_one_le_right (by positivity) hmass))

namespace Twin
variable {X Y : Vec 4} {H : ℝ}

theorem longer (hb : 2/3 ≤ b) (hH : 0 < H)
    (hX : 2*b*H ≤ |X ⬝ᵥ v|) (hY : H ≤ |Y ⬝ᵥ v|)
    (hxy : |Y ⬝ᵥ v| ≤ |X ⬝ᵥ v|) (hx : X 0-X 1 = 2*b ∧ X 2 = 0)
    (hy : Y 0-Y 1 = 0 ∧ Y 2 = 1) :
    let d := Y - ((Y ⬝ᵥ v)/(X ⬝ᵥ v)) • X
    ∃ i : Fin 4, i ≠ 2 ∧ i ≠ 3 ∧ 1 ≤ |d i|+|d 2| ∧
      3*H ≤ (|d i|+|d 2|) * (|X ⬝ᵥ v|+|Y ⬝ᵥ v|) := by
  intro d
  have hp : 0 < |X ⬝ᵥ v| := hH.trans_le (hY.trans hxy)
  have hb' : 0 < b := by linarith
  have he : |d 0-d 1| = 2*(b*(|Y ⬝ᵥ v|/|X ⬝ᵥ v|)) := by
    rw [show d 0-d 1 = (Y 0-Y 1) - (Y ⬝ᵥ v)/(X ⬝ᵥ v)*(X 0-X 1) by
      simp only [d,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring,hy.1,hx.1,zero_sub,
      abs_neg,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*b)]
    ring
  have hd : |d 2| = 1 := by simp [d,hx.2,hy.2]
  have hmax : ∃ i : Fin 4, i ≠ 2 ∧ i ≠ 3 ∧ b*(|Y ⬝ᵥ v|/|X ⬝ᵥ v|) ≤ |d i| := by
    have h := abs_sub (d 0) (d 1)
    rcases le_total |d 0| |d 1| with h'|h'
    · exact ⟨1,by decide,by decide,by linarith⟩
    exact ⟨0,by decide,by decide,by linarith⟩
  obtain ⟨i,hi2,hi3,hi⟩ := hmax
  refine ⟨i,hi2,hi3,by rw [hd];exact le_add_of_nonneg_left (abs_nonneg _),?_⟩
  have h1 := mul_le_mul_of_nonneg_right hi hp.le
  rw [mul_assoc,div_mul_cancel₀ _ hp.ne'] at h1
  rw [hd]
  have h2 := mul_le_mul_of_nonneg_left hY hb'.le
  nlinarith [mul_nonneg (abs_nonneg (d i)) (abs_nonneg (Y ⬝ᵥ v))]

theorem shorter (hb : 2/3 ≤ b) (hH : 0 < H)
    (hX : 2*b*H ≤ |X ⬝ᵥ v|) (hxy : |X ⬝ᵥ v| ≤ |Y ⬝ᵥ v|)
    (hx : X 0-X 1 = 2*b) (hy : Y 0-Y 1 = 0) :
    let d := X - ((X ⬝ᵥ v)/(Y ⬝ᵥ v)) • Y
    1 ≤ |d 0|+|d 1| ∧ 3*H ≤ (|d 0|+|d 1|) * (|X ⬝ᵥ v|+|Y ⬝ᵥ v|) := by
  intro d
  have he : 2*b ≤ |d 0|+|d 1| := by
    apply le_trans _ (abs_sub _ _)
    rw [show d 0-d 1 = (X 0-X 1) - (X ⬝ᵥ v)/(Y ⬝ᵥ v)*(Y 0-Y 1) by
      simp only [d,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring,hx,hy,mul_zero,sub_zero]
    exact le_abs_self _
  refine ⟨by linarith,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (show 4/3 ≤ |d 0|+|d 1| by linarith) (by positivity))
  nlinarith

