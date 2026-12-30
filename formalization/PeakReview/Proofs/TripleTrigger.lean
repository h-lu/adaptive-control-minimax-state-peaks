module

public import PeakReview.Proofs.EdgeRow

/-! If a three-coordinate section has excessive response then a maximal two-row minor suffices. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Triple

variable {e H J : ℝ} {d p y w : Vec 3}

structure Skew (s : Vec 4) : Prop where
  last : s 3 = 1
  h01 : s 1 ≤ s 0
  h12 : s 2 ≤ s 1
  low : 3 < s 2
  gap : s 2 + 2 < s 0
  upper : total s < 16

theorem Skew.sum (h : Skew s) : total s = s 0+s 1+s 2+1 := by
  rw [total,Fin.sum_univ_four,h.last]

theorem Skew.lower (h : Skew s) : 12 < total s := by
  linarith [h.sum,h.gap,h.low,h.h12]

theorem Skew.big (h : Skew s) : 0 < s 0 := by linarith [h.gap,h.low]

theorem Skew.pos (h : Skew s) (i) : 0 < s i := by
  have := h.low
  have := h.h12
  have := h.gap
  have := h.last
  fin_cases i <;> norm_num <;> linarith

theorem Skew.max (h : Skew s) : s 0 = ‖s‖ := by
  refine le_antisymm ((le_abs_self _).trans (abs_coord _ _)) ((norm_iff h.big.le).mpr ?_)
  intro i
  rw [abs_of_pos (h.pos i)]
  fin_cases i <;> norm_num <;> linarith [h.low,h.h12,h.h01,h.last]

theorem skew_touch (hq : 0 < q) (h : Skew s) (hu : Small s u)
    (hk : k ≠ 0) (ha : |a| = 1) :
    let z := high q s u k a
    0 < B s z ∧ touches s z k := by
  intro z
  let X := 16-total s
  have hx : 0 < X := sub_pos.mpr h.upper
  have hm (i) : |res s u 0 i| < X := by unfold X;linarith [hu 0 h.max i]
  have he : 2*X ≤ |res s z 0 k| := by
    have he' : res s z 0 k = res s u 0 k+a*(total s+q) := by
      unfold z res
      rw [high_self,high_other hk.symm,add_sub_right_comm]
    have hh := abs_sub (res s z 0 k) (res s u 0 k)
    rw [show res s z 0 k - res s u 0 k = a*(total s+q) by rw [he',add_sub_cancel_left],
      abs_mul,ha,one_mul,abs_of_pos (by linarith [h.lower] : 0 < total s+q)] at hh
    have hh' := hm k
    unfold X at *
    linarith [h.lower]
  apply touch_of (j := 0)
  · rw [res_area h.big]
    exact mul_pos h.big (by linarith)
  intro i j hi hj
  rw [res_area h.big,h.max]
  apply (res_bound s z 0 i j).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [show res s z 0 i = _ from res_other hk hi s u q a,
    show res s z 0 j = _ from res_other hk hj s u q a]
  linarith [hm i,hm j]

theorem skew_attack (hq : 0 < q) (h : Skew s) (hu : Small s u)
    {p : Vec 4} (hp : p ∈ flat s) (he : 16-total s ≤ |p ⬝ᵥ u|) (hk : k ≠ 0) (hs : |p k| = 1) :
    victory q s u := by
  let a := outwardUnit (p ⬝ᵥ u) * p k
  have ha : |a| = 1 := by simp [a,abs_mul,hs]
  obtain ⟨hb,ht⟩ := skew_touch hq h hu hk ha
  apply high_win hq ha (k := k)
  apply touches_win hq hb ht hp
  have hsq : p k * p k = 1 := by rw [←sq,←sq_abs,hs,one_pow]
  rw [high_dot,show a*(total s+q)*p k = outwardUnit (p ⬝ᵥ u)*(total s+q) by
    unfold a;linear_combination outwardUnit (p ⬝ᵥ u)*(total s+q)*hsq,
    outward_add _ (by linarith [h.lower])]
  linarith

theorem skew_small (hq : 0 < q) (h : Skew s) (hu : Small s u)
    (hw : ¬victory q s u) (hp : p ∈ central s 1) :
    |p ⬝ᵥ front3 u| ≤ 16-total s := by
  have ht : 0 < front3 s 1 := h.pos _
  have ht' : 0 < front3 s 2 := h.pos _
  obtain ⟨d,hd,ho,he,hs⟩ := edge ht ht' hp.1 hp.2 (front3 u)
  have hflat : embed d ∈ flat s := by
    refine ⟨?_,by rw [embed_dot,ho]⟩
    intro i
    cases i using Fin.lastCases with
    | last => exact abs_zero.le.trans zero_le_one
    | cast i => rw [embed_cast];exact hd i
  by_contra! hh
  have hgap : 16-total s ≤ |embed d ⬝ᵥ u| := by rw [embed_dot];exact hh.le.trans he
  apply hw
  rcases hs with h₁|h₂
  · exact skew_attack hq h hu hflat hgap (by decide : (1 : Fin 4) ≠ 0) h₁
  exact skew_attack hq h hu hflat hgap (by decide : (2 : Fin 4) ≠ 0) h₂

