module

public import PeakReview.Proofs.AtX

/-! The two-plane elimination uses the earlier lower determinant and the two later upper determinants. -/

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

namespace Last.Valid
variable {U : Last} (h : U.Valid H)
include h

theorem both_hi (hu : (N₀:ℝ)*|f ⬝ᵥ H.x| ≤ u) (hh : (N₀:ℝ)*|f ⬝ᵥ H.v| ≤ k)
    (hm : (N₀:ℝ)*|f ⬝ᵥ H.z| ≤ m) :
    (N₀:ℝ)*|f ⬝ᵥ H.x| ≤ U.both u k m := by
  unfold both
  split
  · next hl =>
    refine min_up hu (ceil hl ?_)
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul]
    have hp := h.stage.saved.2.2.1
    have h₁ := upper_product tpos (abs_nonneg _) (abs_nonneg _) h.det_z.2.2.2 hh
    have h₂ := upper_product tpos (abs_nonneg _) (abs_nonneg _) h.det_v.2.2.2 hm
    have he : |f ⬝ᵥ H.x| *|cross H.v H.z| ≤
        |cross H.x H.z| *|f ⬝ᵥ H.v| + |cross H.x H.v| *|f ⬝ᵥ H.z| := by
      have ha := Slab.dot_cross f H.x H.v H.z
      rw [←abs_mul,sub_eq_iff_eq_add.mp ha]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_neg,abs_mul,add_comm,mul_comm |f ⬝ᵥ H.z|,mul_comm |f ⬝ᵥ H.v|]
    have hn := (num tpos).le
    change _ ≤ (U.two.det.hi:ℝ)*k+(absI U.xv).hi*m
    linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hn (abs_nonneg (f ⬝ᵥ H.x))),
      mul_le_mul_of_nonneg_left he (sq_nonneg (N₀:ℝ)),h₁,h₂]
  exact hu

theorem first_f : (N₀:ℝ)*H.F ≤ U.F₁ := by
  unfold Later.F
  rw [←signed_value abs_one]
  have hc := h.base.star_caps h.f_member
  exact min_up (h.two_valid.raw_star h.f_member)
    (slab_value h.hx h.base.hv h.det_v.2 hc.1 hc.2.1 h.f_v)

theorem first_g : (N₀:ℝ)*H.G ≤ U.G₁ := by
  unfold Later.G
  rw [←signed_value abs_one]
  have hc := h.base.second_caps h.g_member
  exact min_up (h.two_valid.raw_second h.g_member)
    (slab_value h.hx h.base.hv h.det_v.2 hc.1 hc.2.1 h.g_v)

theorem second_f : (N₀:ℝ)*H.F ≤ U.F₂ := by
  have hf := h.first_f
  unfold Later.F at hf ⊢
  rw [←signed_value abs_one] at hf ⊢
  exact h.both_hi (min_up hf (h.two_valid.star_hi h.f_member))
    h.f_v (h.base.star_caps h.f_member).2.2

theorem second_g : (N₀:ℝ)*H.G ≤ U.G₂ := by
  have hg := h.first_g
  unfold Later.G at hg ⊢
  rw [←signed_value abs_one] at hg ⊢
  exact h.both_hi (min_up hg (h.two_valid.second_hi h.g_member))
    h.g_v (h.base.second_caps h.g_member).2.2

