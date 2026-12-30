module

public import PeakReview.Proofs.SignedGrid
public import PeakReview.Proofs.Actual

/-! The directed estimates for the preceding observation are used only on actual differences. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

namespace E7

local notation "N₀" => tScale
variable {J I : ZI} {i : Fin 32} {j : Fin 2} {p : Bool}

theorem older_core (hx : rayIn N₀ P x) (hz : rayIn N₀ Q z) (hm : (N₀:ℝ)*|cross x z| ≤ m)
    (ha : (N₀:ℝ)*|f 0| ≤ A) (hb : (N₀:ℝ)*|f 1| ≤ B)
    (hy : ∀ j, |y j| ≤ 1) (hc : p=false → A=N₀ ∧ B=N₀)
    (hl : ((r-N₀+g:ℤ):ℝ) ≤ N₀*(y ⬝ᵥ z))
    (ht : ((r-N₀+g+(if p then g/2 else 0):ℤ):ℝ) ≤ N₀*(f ⬝ᵥ z))
    (hu : (N₀:ℝ)*|(f-y) ⬝ᵥ x| ≤ u) :
    (N₀:ℝ)*|(f-y) ⬝ᵥ x| ≤ olderI P Q m r g A B u p := by
  have hh := axis_score hx hz hm (full_coord (hy 0)) (full_coord (hy 1)) hl (full_box hx hy)
  unfold olderI
  dsimp only
  rw [Int.cast_min]
  refine le_min hu ?_
  rw [←score_gap hx Q z]
  cases p
  · obtain ⟨rfl,rfl⟩ := hc rfl
    have hf (i) : |f i| ≤ 1 := by
      apply le_of_mul_le_mul_left _ (num tpos)
      rw [mul_one];fin_cases i
      · exact ha
      exact hb
    simp only [Bool.false_eq_true,↓reduceIte,add_zero,Bool.not_true] at ht ⊢
    exact same_scores tpos (axis_score hx hz hm ha hb ht (full_box hx hf)) hh
  exact scores tpos (axis_score hx hz hm ha hb ht (pair_box hx ha hb)) hh

variable {I₀ : Family}

theorem older (h : Data D H) (hx : rayIn N₀ P x) (hz : rayIn N₀ Q H.z)
    (hm : (N₀:ℝ)*|cross x H.z| ≤ m) (hf : f ∈ difference H I₀)
    (ha : (N₀:ℝ)*caps H I₀ 0 ≤ A) (hb : (N₀:ℝ)*caps H I₀ 1 ≤ B)
    (hc : I₀ ≠ .star → A=N₀ ∧ B=N₀) (hr : (r:ℝ) ≤ N₀*|H.v I₀.row|)
    (hg : (g:ℝ) ≤ N₀*(if I₀=.second then 0 else H.g))
    (hu : (N₀:ℝ)*|f ⬝ᵥ x| ≤ u) :
    (N₀:ℝ)*|f ⬝ᵥ x| ≤ olderI P Q m r g A B u (decide (I₀=.star)) := by
  obtain ⟨p,hp,y,hy,hi,σ,hσ,rfl⟩ := represented hf
  obtain ⟨w,hw,hl,ht⟩ := h.old_min I₀
  have hτ : |sign (H.v I₀.row)|=1 := outward_abs _
  have hcap := h.cap_row I₀ hτ hp hw hi
  have hlow : ((r-N₀+g:ℤ):ℝ) ≤ N₀*oldLow H I₀ := by
    rw [Int.cast_add,Int.cast_sub,oldLow]
    linarith only [hr,hg]
  have hex : ((r-N₀+g+(if decide (I₀=.star) then g/2 else 0):ℤ):ℝ) ≤ N₀*oldExtra H I₀ := by
    rw [Int.cast_add,oldExtra,mul_add]
    refine add_le_add hlow ?_
    by_cases he : I₀=.star
    · simp only [he,reduceCtorEq,decide_true,↓reduceIte] at hg ⊢
      linarith only [half_down hg]
    simp [he]
  rw [signed_value hσ,signed_pair_value hτ p w y x] at hu ⊢
  have hn := (num tpos).le
  exact older_core hx hz hm ((mul_le_mul_of_nonneg_left (hcap 0) hn).trans ha)
    ((mul_le_mul_of_nonneg_left (hcap 1) hn).trans hb)
    (sep_coord hτ ((h.active _).2.2.2 hy) ((h.start _).2.2.2 hw))
    (fun he => hc (of_decide_eq_false he)) (hlow.trans (mul_le_mul_of_nonneg_left (hl y hy) hn))
    (hex.trans (mul_le_mul_of_nonneg_left (ht p hp hi) hn)) hu

