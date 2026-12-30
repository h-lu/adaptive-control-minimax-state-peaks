module

public import PeakReview.Proofs.FourTest

/-! The first-input residual test of Appendix F, for every maximal first coordinate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

theorem high_res (hkj : k ≠ j) (ht : 0 ≤ total s) (hq : 0 < q) (u : Vec 4) :
    |res s (high q s u k (outwardUnit (res s u j k))) j k| = |res s u j k| + (total s+q) := by
  unfold res
  rw [high_self,high_other hkj.symm,add_sub_right_comm,outward_add _ (by positivity)]

theorem res_other (hkj : k ≠ j) (h : i ≠ k) (s u : Vec 4) (q a : ℝ) :
    res s (high q s u k a) j i = res s u j i := by
  rw [res,high_other h,high_other hkj.symm];rfl

theorem res_middle (hq : 0 < q) (hj : 0 < s j) (hmax : s j = ‖s‖) (hkj : k ≠ j)
    (hlarge : 16+q ≤ |res s z j k|) (hbig : ∀ i, |res s z j i| ≤ |res s z j k|) :
    middle q s z k := by
  obtain ⟨i,hik,hij,hi⟩ := argmax2 k j (fun i => |res s z j i|)
  have hb : 0 < B s z := by
    apply lt_of_lt_of_le _ (area_le _ _ k j)
    rw [res_area hj]
    exact mul_pos hj (by linarith)
  obtain ⟨p,hp,he⟩ := B_attain (hj.trans_eq hmax) hb
  apply grow hq hb hik hij hkj hp
  · rw [he,abs_of_pos (div_pos hb (hj.trans_eq hmax)),res_area hj,←hmax]
    apply le_trans (mul_le_mul_of_nonneg_right hlarge hb.le)
    exact le_of_eq (by field_simp)
  rw [res_area hj,res_area hj,←mul_add,hmax]
  apply B_bound _ (hbig i)
  intro l hl
  by_cases h : l = j
  · rw [h,res_self hj,abs_zero];exact abs_nonneg _
  exact hi _ hl h

theorem trigger (hq : 0 < q) (ht : 0 ≤ total s) (hj : 0 < s j) (hmax : s j = ‖s‖)
    (h : 16 ≤ total s + |res s u j i|) : victory q s u := by
  obtain ⟨k,hk,hk',he⟩ := argmax2 j j (fun i => |res s u j i|)
  have hmax' (l) : |res s u j l| ≤ |res s u j k| := by
    by_cases h : l=j
    · rw [h,res_self hj,abs_zero];exact abs_nonneg _
    exact he l h h
  let a := outwardUnit (res s u j k)
  apply high_win (k := k) hq (show |a| = 1 from outward_abs _)
  apply res_middle hq hj hmax hk
  · rw [high_res hk ht hq]
    linarith [hmax' i]
  intro l
  by_cases h : l=k
  · subst l;exact le_rfl
  rw [res_other hk h,high_res hk ht hq]
  exact (hmax' l).trans (le_add_of_nonneg_right (by positivity))

theorem use_small (hq : 0 < q) (hs : ∀ i, 0 < s i)
    (h : Small s u → victory q s u) : victory q s u := by
  by_cases he : Small s u
  · exact h he
  unfold Small at he
  push Not at he
  obtain ⟨j,hj,i,hi⟩ := he
  exact trigger hq (Finset.sum_nonneg fun k _ => (hs k).le) (hs j) hj hi

theorem sum_force (hq : 0 < q) (hs : ∀ i, 0 < s i) (ht : 16 ≤ total s) :
    force q (target q) 3 q (prior 4 1) s := by
  intro u
  obtain ⟨i,hi⟩ := norm_attained (by decide : 1 ≤ 4) s
  rw [abs_of_pos (hs _)] at hi
  exact trigger (i := i) hq (by linarith) (hs i) hi
    (ht.trans (le_add_of_nonneg_right (abs_nonneg _)))

