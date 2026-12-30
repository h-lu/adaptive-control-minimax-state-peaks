module

public import PeakReview.Proofs.CenterTools

/-! The unique positive cubic root and the lower-test radius. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

theorem cubic_strict (hx : 1 ≤ a) (hy : a < b) : cubic a < cubic b := by
  have h : 0 < 2*b^2+2*a*b+2*a^2-b-a-1 := by nlinarith
  unfold cubic
  linarith [mul_pos (sub_pos.mpr hy) h]

theorem cubic_above (ha : 0 < a) (he : cubic a = 0) : 1 < a := by
  by_contra! h
  unfold cubic at he
  nlinarith [mul_le_of_le_one_right (sq_nonneg a) h]

theorem cubic_unique (ha : 0 < a) (he : cubic a = 0) (hb : 0 < b) (hf : cubic b = 0) :
    a = b := by
  rcases lt_trichotomy a b with h|h|h
  · linarith [cubic_strict (cubic_above ha he).le h]
  · exact h
  linarith [cubic_strict (cubic_above hb hf).le h]

theorem bracket : 1233/1000 < threshold ∧ threshold < 617/500 ∧ cubic threshold = 0 := by
  have hc : Continuous cubic := by unfold cubic;fun_prop
  have hl : cubic (1233/1000) < 0 := by norm_num [cubic]
  have hr : 0 < cubic (617/500) := by norm_num [cubic]
  obtain ⟨d,⟨hd,hd'⟩,he⟩ := intermediate_value_Icc (by norm_num : (1233:ℝ)/1000 ≤ 617/500)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hl.le,hr.le⟩)
  have hp : 0 < d := by linarith
  have ht : threshold = d := by
    have hs : {x : ℝ | 0 < x ∧ cubic x=0} = {d} := by
      ext x
      exact ⟨fun hx => cubic_unique hx.1 hx.2 hp he,by rintro (rfl : x=d); exact ⟨hp,he⟩⟩
    rw [threshold,hs,csInf_singleton]
  rw [ht]
  exact ⟨hd.lt_of_ne (fun h => hl.ne (by rw [h,he])),
    hd'.lt_of_ne (fun h => hr.ne' (by rw [←h,he])),he⟩

theorem threshold_gt : 1 < threshold := by linarith [bracket.1]
theorem threshold_pos : 0 < threshold := zero_lt_one.trans threshold_gt
theorem threshold_unique (hd : 0 < D) (he : cubic D = 0) : D = threshold :=
  cubic_unique hd he threshold_pos bracket.2.2

def cap := (1+Real.sqrt 3)/2
def test (D q : ℝ) := P D+D*((4*q^2-2*q)*D-2*q-2)/(1+4*q)

theorem above : threshold < cap := by
  unfold cap
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg (3:ℝ),bracket.2.1]

theorem cap_eq : 4*cap^2 = 4*cap+2 := by
  unfold cap
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem test_strict (ht : threshold < D) : P D < test D (min D cap) := by
  let q := min D cap
  have hq := lt_min ht above
  have hp : 1 < q := threshold_gt.trans hq
  have he : 0 < cubic q := bracket.2.2.symm.trans_lt (cubic_strict threshold_gt.le hq)
  have hh : 0 < (4*q^2-2*q)*D-2*q-2 := by
    unfold cubic at he
    linarith [mul_le_mul_of_nonneg_left (min_le_left D cap : q ≤ D)
      (show 0 ≤ 4*q^2-2*q by nlinarith)]
  have hd := threshold_pos.trans ht
  exact lt_add_of_pos_right _ (div_pos (mul_pos hd hh) (by change 0 < 1+4*q;linarith))

theorem test_cap (ht : cap ≤ D) :
    test D (min D cap) = 1+(3-Real.sqrt 3)*D+(1+Real.sqrt 3)*D^2 := by
  rw [min_eq_right ht,test,cap,P]
  have h := Real.sqrt_nonneg (3:ℝ)
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

