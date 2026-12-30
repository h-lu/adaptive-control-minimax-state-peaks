module

public import PeakReview.Proofs.FourGrow

/-! A maximal minor through the high coordinate, or a large residual relative to a largest coordinate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

def touches (s z : Vec 4) (k : Fin 4) :=
  ∃ j, k ≠ j ∧ B s z = |area s z k j|

theorem argmax2 (k j : Fin 4) (f : Fin 4 → ℝ) :
    ∃ i, i ≠ k ∧ i ≠ j ∧ ∀ l, l ≠ k → l ≠ j → f l ≤ f i := by
  obtain ⟨l,hl⟩ := Attack.outside (r := ![k,j]) (by decide : 2 < 4)
  have hn : (Finset.univ.filter fun i => i ≠ k ∧ i ≠ j).Nonempty :=
    ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hl 0).symm,(hl 1).symm⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ f hn
  exact ⟨i,(Finset.mem_filter.mp hi).2.1,(Finset.mem_filter.mp hi).2.2,
    fun a h₁ h₂ => hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,h₂⟩)⟩

theorem touches_win (hq : 0 < q) (hb : 0 < B s z) (ht : touches s z k) {p : Vec 4}
    (hp : p ∈ flat s) (he : 16+q ≤ |p ⬝ᵥ z|) : middle q s z k := by
  obtain ⟨j,hkj,hj⟩ := ht
  obtain ⟨i,hik,hij,_⟩ := argmax2 k j (fun _ => 0)
  apply grow hq hb hik hij hkj hp
  · rw [←hj,mul_comm (16+q)]
    exact mul_le_mul_of_nonneg_left he hb.le
  rw [←hj]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem touch_of (h : 0 < |area s z k j|)
    (he : ∀ i l, i ≠ k → l ≠ k → |area s z i l| ≤ |area s z k j|) :
    0 < B s z ∧ touches s z k := by
  have hb := h.trans_le (area_le _ _ _ _)
  refine ⟨hb,?_⟩
  obtain ⟨i,l,hi⟩ := area_max s z
  by_cases h₁ : i = k
  · subst i
    exact ⟨l,fun e => by rw [e,area_self,abs_zero] at hi;linarith,hi⟩
  by_cases h₂ : l = k
  · subst l
    exact ⟨i,Ne.symm h₁,hi.trans (area_abs ..)⟩
  exact ⟨j,fun e => by rw [e,area_self,abs_zero] at h;linarith,
    le_antisymm (hi.le.trans (he i l h₁ h₂)) (area_le ..)⟩

def res (s u : Vec 4) (j i : Fin 4) := u i - s i * (u j/s j)

def Small (s u : Vec 4) :=
  ∀ j, s j = ‖s‖ → ∀ i, total s + |res s u j i| < 16

theorem res_area (hj : 0 < s j) (u : Vec 4) (i : Fin 4) :
    |area s u i j| = s j * |res s u j i| := by
  rw [←abs_of_pos hj,←abs_mul]
  congr 1
  unfold res area
  field_simp

theorem res_self (hj : 0 < s j) (u : Vec 4) : res s u j j = 0 := by
  unfold res
  field_simp
  ring

theorem res_bound (s z : Vec 4) (j i l : Fin 4) :
    |area s z i l| ≤ ‖s‖ * (|res s z j i| + |res s z j l|) := by
  have he : area s z i l = s l * res s z j i - s i * res s z j l := by
    unfold res area;ring
  rw [he,mul_add]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (abs_coord _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (abs_coord _ _) (abs_nonneg _))

theorem B_bound {m : ℝ} (hm : ∀ i, i ≠ k → |res s z j i| ≤ m)
    (hk : m ≤ |res s z j k|) :
    B s z ≤ ‖s‖ * (|res s z j k| + m) := by
  obtain ⟨i,l,hi⟩ := area_max s z
  by_cases h : i = l
  · have hm' : 0 ≤ m := by
      obtain ⟨i,h,_⟩ := argmax2 k k (fun _ => 0)
      exact (abs_nonneg _).trans (hm i h)
    rw [hi,h,area_self,abs_zero];positivity
  rw [hi]
  apply (res_bound _ _ j _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases he : i = k
  · subst i;exact add_le_add_right (hm _ (Ne.symm h)) _
  by_cases he' : l = k
  · subst l;rw [add_comm];exact add_le_add_right (hm _ he) _
  exact add_le_add ((hm _ he).trans hk) (hm _ he')

