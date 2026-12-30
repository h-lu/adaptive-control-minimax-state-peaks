module

public import PeakReview.Proofs.Twins

/-! When two equal first coordinates are followed by a large input difference. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Twin

theorem area_away (ha : 3 < a) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i : Fin 4, i ≠ 0 → |res (state₁ a) z 1 i| ≤ r)
    (hi : i ≠ 0) (hj : j ≠ 0) : |area (state₁ a) z i j| ≤ a*r := by
  let s := state₁ a
  have hp : 0 < a := by linarith
  have h1 : 0 < s 1 := hp
  by_cases hi' : i=1
  · subst i
    rw [area_abs,res_area h1]
    exact mul_le_mul_of_nonneg_left (h _ hj) hp.le
  by_cases hj' : j=1
  · subst j
    rw [res_area h1]
    exact mul_le_mul_of_nonneg_left (h _ hi) hp.le
  have small (k : Fin 4) (hk : k ≠ 0) (hk' : k ≠ 1) : s k = 1 := by
    fin_cases k <;> first | contradiction | rfl
  have he : area s z i j = res s z 1 i - res s z 1 j := by
    unfold area res
    rw [small _ hi hi',small _ hj hj'];ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (h _ hi) (h _ hj)).trans (by nlinarith))

theorem gap_touch (ha : 3 < a) (hs : Small (state₁ a) u)
    (hz : ∀ i, i ≠ 0 → z i = u i)
    (hg : total (state₁ a) ≤ |z 0-z 1|) :
    0 < B (state₁ a) z ∧ touches (state₁ a) z 0 := by
  have ha' : 0 < a := by linarith
  have hp : 0 < |z 0-z 1| := by linarith [total_eq a]
  have he : |area (state₁ a) z 0 1| = a * |z 0-z 1| := by
    rw [show area (state₁ a) z 0 1 = a*(z 0-z 1) by change z 0*a-a*z 1=_;ring,
      abs_mul,abs_of_pos ha']
  apply touch_of (k := 0) (j := 1) (by rw [he];positivity)
  intro i j hi hj
  rw [he]
  refine area_away ha hp.le ?_ hi hj
  intro l hl
  have hu := hs 1 (max_one ha) l
  rw [show res (state₁ a) z 1 l = res (state₁ a) u 1 l by rw [res,hz l hl,hz 1 (by decide)];rfl]
  linarith [total_eq a]

theorem gap (hq : 0 < q) (ha : 3 < a) (h : 4 ≤ |u 0-u 1|) :
    victory q (state₁ a) u := by
  have ha' : 0 < a := by linarith
  have hr : 0 < ratio a := by linarith [(ratio_bounds ha).1]
  apply use_small hq (by intro i;fin_cases i <;> simp [state₁,ha'])
  intro hs
  let σ := outwardUnit (u 0-u 1)
  let z := high q (state₁ a) u 0 σ
  apply high_win (k := 0) hq (show |σ|=1 from outward_abs _)
  have hz (i : Fin 4) (hi : i ≠ 0) : z i = u i := high_other hi _ _ _ _
  have he : |z 0-z 1| = |u 0-u 1|+(total (state₁ a)+q) := by
    rw [hz 1 (by decide),show z 0 = u 0+σ*(total (state₁ a)+q) from high_self ..,
      add_sub_right_comm,outward_add _ (by linarith [total_eq a])]
  have hl : 16+q ≤ 2 * |diff a ⬝ᵥ z| := by
    rw [eval_diff,abs_mul,abs_of_pos hr]
    have he' := mul_le_mul_of_nonneg_right (ratio_bounds ha).1 (abs_nonneg (z 0-z 1))
    linarith [total_eq a]
  have slots : Slots 0 1 2 3 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact square hq slots (twin_plate ha) rfl rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    (.inl hl) (.inr (gap_touch ha hs hz (by linarith)))

