module

public import PeakReview.Proofs.PanelSlice

/-! The relaxed coordinate caps bound every actual signed difference. -/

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

theorem slab_value (hx : rayIn N₀ P x) (hz : rayIn N₀ Q z) (ht : magIn N₀ Z |cross x z|)
    (ha : (N₀:ℝ)*|f 0| ≤ A) (hb : (N₀:ℝ)*|f 1| ≤ B) (hm : (N₀:ℝ)*|f ⬝ᵥ z| ≤ m) :
    (N₀:ℝ)*|f ⬝ᵥ x| ≤ slabBound N₀ 1 P Q Z.hi m A B := by
  have hh : f ∈ sliced z 0 |f 0| |f 1| |f ⬝ᵥ z| := ⟨le_rfl,le_rfl,by rw [sub_zero]⟩
  exact (mul_le_mul_of_nonneg_left (Slab.central hh x) (num tpos).le).trans
    (central_up tpos (by decide : (0:ℤ)<1) hx hz (by rw [mul_one];exact ht)
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) ha hb hm)

namespace Base.Valid
variable {W : Base} (h : W.Valid H)

include h

theorem first_caps (hf : f ∈ difference H .first) :
    (N₀:ℝ)*|f 0| ≤ N₀ ∧ (N₀:ℝ)*|f 1| ≤ N₀ ∧ (N₀:ℝ)*|f ⬝ᵥ H.z| ≤ W.m := by
  have he := h.realData.relaxed _ hf
  have hh := he.2.2
  rw [sub_zero,slabWidth,ite_eq_right (by decide : Family.first ≠ .star),sub_zero] at hh
  exact ⟨full_coord he.1,full_coord he.2.1,
    (mul_le_mul_of_nonneg_left hh (num tpos).le).trans h.m_hi⟩

theorem second_caps (hf : f ∈ difference H .second) :
    (N₀:ℝ)*|f 0| ≤ N₀ ∧ (N₀:ℝ)*|f 1| ≤ N₀ ∧ (N₀:ℝ)*|f ⬝ᵥ H.z| ≤ W.n₂ := by
  have he := h.realData.relaxed _ hf
  have hh := he.2.2
  rw [sub_zero,slabWidth,ite_eq_right (by decide : Family.second ≠ .star),sub_zero] at hh
  exact ⟨full_coord he.1,full_coord he.2.1,
    (mul_le_mul_of_nonneg_left hh (num tpos).le).trans h.n_hi⟩

theorem star_caps (hf : f ∈ difference H .star) :
    (N₀:ℝ)*|f 0| ≤ W.A ∧ (N₀:ℝ)*|f 1| ≤ W.B ∧ (N₀:ℝ)*|f ⬝ᵥ H.z| ≤ W.mr := by
  have he := h.realData.relaxed _ hf
  have hh := he.2.2
  rw [sub_zero] at hh
  have hn := (num tpos).le
  exact ⟨(mul_le_mul_of_nonneg_left he.1 hn).trans h.A_hi,
    (mul_le_mul_of_nonneg_left he.2.1 hn).trans h.B_hi,
    (mul_le_mul_of_nonneg_left hh hn).trans h.mr_hi⟩

end Base.Valid
namespace Panel.Valid
variable {U : Panel} (h : U.Valid H x)
include h

theorem raw_first (hf : f ∈ difference H .first) : (N₀:ℝ)*|f ⬝ᵥ x| ≤ U.rawF := by
  obtain ⟨ha,hb,hz⟩ := h.base.first_caps hf
  exact slab_value h.hx h.base.hz h.ht ha hb hz

theorem raw_second (hf : f ∈ difference H .second) : (N₀:ℝ)*|f ⬝ᵥ x| ≤ U.rawS := by
  obtain ⟨ha,hb,hz⟩ := h.base.second_caps hf
  exact slab_value h.hx h.base.hz h.ht ha hb hz

theorem raw_star (hf : f ∈ difference H .star) : (N₀:ℝ)*|f ⬝ᵥ x| ≤ U.rawP := by
  obtain ⟨ha,hb,hz⟩ := h.base.star_caps hf
  exact slab_value h.hx h.base.hz h.ht ha hb hz

