module

public import PeakReview.Proofs.PanelOuter

/-! The three row-wise minima bound actual differences in all four domains. -/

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

namespace Panel.Valid
variable {U : Panel} (h : U.Valid H x)
include h

theorem first_hi (hf : f ∈ difference H .first) : (N₀:ℝ)*|f ⬝ᵥ x| ≤ U.first := by
  have hd := h.base.realData
  unfold first
  split
  · have ht := older (A := N₀) (B := N₀) (I₀ := .first) hd h.hx h.base.hz h.ht.2.2 hf
      (by simp [caps]) (by simp [caps]) (fun _ => ⟨rfl,rfl⟩)
      h.base.hv.2.1.2.1 h.base.hg.2 (h.raw_first hf)
    simpa only [reduceCtorEq,decide_false] using ht
  next he =>
    have hh := hd.slice_bound he hf x
    rw [rowBound,ite_eq_right he,ite_eq_right (by decide : Family.first ≠ .star)] at hh
    exact min_up (h.raw_first hf)
      ((mul_le_mul_of_nonneg_left hh (num tpos).le).trans (h.radii he).1)

theorem second_hi (hf : f ∈ difference H .second) : (N₀:ℝ)*|f ⬝ᵥ x| ≤ U.second := by
  have hd := h.base.realData
  unfold second
  split
  · have ht := older (A := N₀) (B := N₀) (I₀ := .second) (g := 0) hd h.hx h.base.hz h.ht.2.2 hf
      (by simp [caps]) (by simp [caps]) (fun _ => ⟨rfl,rfl⟩)
      h.base.hv.2.2.2.1 (by simp) (h.raw_second hf)
    simpa only [reduceCtorEq,decide_false] using ht
  next he =>
    have hh := hd.slice_bound he hf x
    rw [rowBound,ite_eq_right he,ite_eq_right (by decide : Family.second ≠ .star)] at hh
    exact min_up (h.raw_second hf)
      ((mul_le_mul_of_nonneg_left hh (num tpos).le).trans (h.radii he).2)

theorem star_hi (hf : f ∈ difference H .star) : (N₀:ℝ)*|f ⬝ᵥ x| ≤ U.star := by
  have hd := h.base.realData
  unfold star
  split
  · have ht := older (I₀ := .star) hd h.hx h.base.hz h.ht.2.2 hf h.base.A_hi h.base.B_hi
      (fun he => (he rfl).elim) h.base.hv.2.1.2.1 h.base.hg.2 (h.raw_star hf)
    simpa only [decide_true] using ht
  next he =>
    have hh := hd.slice_bound he hf x
    rw [rowBound,ite_eq_right he,ite_eq_left rfl] at hh
    exact min_up (h.raw_star hf)
      ((mul_le_mul_of_nonneg_left hh (num tpos).le).trans (h.paired he).2.1)

omit h in
theorem radius_hi {I₀ : Family} (ht : Data D H) (hi : I₀ ≠ .star)
    (hh : ∀ {f}, f ∈ difference H I₀ → (N₀:ℝ)*|f ⬝ᵥ H.v| ≤ m) :
    (N₀:ℝ)*radiusV H I₀.row ≤ m := by
  obtain ⟨p,δ,hp,hm,he⟩ := (rad_greatest (ht.active I₀.row).1 (ht.active I₀.row).2.1 H.v).1
  have hδ : δ ∈ difference H I₀ :=
    ⟨_,hp,_,hm,fun h => (hi h).elim,.inl (by rw [←one_div];module)⟩
  rw [radiusV,he];exact hh hδ

