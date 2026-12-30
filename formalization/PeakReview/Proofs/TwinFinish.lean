module

public import PeakReview.Proofs.TwinBounds

/-! Dominating the third-step inputs by opposite responses, then choosing the reserved row. -/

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
variable {X Y : Vec 4} {H A : ℝ} {F : Rows 4}

theorem finish (hq : 0 < q) (hb : 2/3 ≤ b) (hH : 0 < H) (he : 16+q+q*q ≤ 3*H)
    (hf : populated F) (hs : ∀ i : Fin 4, i ≠ 3 → contains (halfDiff (F i)) X Y)
    (hX : 2*b*H ≤ |X ⬝ᵥ v|) (hY : H ≤ |Y ⬝ᵥ v|)
    (hx : X 0-X 1 = 2*b ∧ X 2 = 0) (hy : Y 0-Y 1 = 0 ∧ Y 2 = 1) :
    force q (target q) 1 (q*q*q) F v := by
  let p := outwardUnit (X ⬝ᵥ v) • X + outwardUnit (Y ⬝ᵥ v) • Y
  have hp (i : Fin 4) (hi : i ≠ 3) : p ∈ halfDiff (F i) :=
    hs i hi _ _ (outward_abs _).le (outward_abs _).le
  have hp' : |p ⬝ᵥ v| = |X ⬝ᵥ v|+|Y ⬝ᵥ v| := by
    rw [show p = _ + _ from rfl,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,
      smul_eq_mul,outward_mul,outward_mul,abs_of_nonneg (by positivity)]
  rcases le_total |Y ⬝ᵥ v| |X ⬝ᵥ v| with h|h
  · obtain ⟨i,hi,hi',hm,hl⟩ := longer hb hH hX hY h hx hy
    have hn := abs_pos.mp (hH.trans_le (hY.trans h))
    exact two_free hq hf (fun j hj => ((hs j hj).kill hn h).1) (subtract_dot hn _) hp
      hi' (by decide) hi hm (by rw [hp'];exact he.trans hl)
  obtain ⟨hm,hl⟩ := shorter hb hH hX h hx.1 hy.1
  have hn := abs_pos.mp (hH.trans_le hY)
  exact two_free hq hf (fun j hj => ((hs j hj).flip.kill hn h).1) (subtract_dot hn _) hp
    (by decide : (0 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 3) (by decide) hm
    (by rw [hp'];exact he.trans hl)

theorem opposite (hq : 0 < q) (hb : 2/3 ≤ b) (hH : 0 < H)
    (he : 16+q+q*q ≤ 3*H) (hA : H ≤ A) (hs : Supply s z X Y (q*q) A H)
    (hx : X 0-X 1 = 2*b ∧ X 2 = 0) (hy : Y 0-Y 1 = 0 ∧ Y 2 = 1) :
    middle q s z 3 := by
  intro u
  let f := outwardUnit (X ⬝ᵥ u)*H
  let g := outwardUnit (Y ⬝ᵥ u)*H
  let w : Vec 4 := ![f,-f,g,0]
  have hw : w ∈ box 4 H := by
    intro i;fin_cases i <;> simp [w,f,g,abs_mul,abs_of_pos hH,hH.le]
  have hp : 0 < b := by linarith
  apply respond w
  apply finish hq hb hH he (supply_pop hs (by positivity)
    (show w ∈ box 4 A from fun i => (hw i).trans hA) rfl)
    (fun i hi => supply_keep hs hi (hw i)) _ _ hx hy
  · have hu : X ⬝ᵥ w = f*(X 0-X 1) + g*X 2 := by
      simp [w,dotProduct,Fin.sum_univ_four];ring
    rw [dotProduct_add,hu,hx.1,hx.2,mul_zero,add_zero,
      show f*(2*b) = outwardUnit (X ⬝ᵥ u)*(2*b*H) by unfold f;ring,
      outward_add _ (by positivity)]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hu : Y ⬝ᵥ w = f*(Y 0-Y 1) + g*Y 2 := by
    simp [w,dotProduct,Fin.sum_univ_four];ring
  rw [dotProduct_add,hu,hy.1,hy.2,mul_zero,zero_add,mul_one,outward_add _ hH.le]
  exact le_add_of_nonneg_left (abs_nonneg _)

