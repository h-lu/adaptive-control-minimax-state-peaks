module

public import PeakReview.Proofs.BothGrid

/-! The two common minimizing witnesses give the final directed cuts on F and G. -/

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

namespace Last
def value (U : Last) (H : Later) (f : Point) := score U.x U.S.w.v H.x H.v f

namespace Valid
variable {U : Last} (h : U.Valid H)
include h

theorem bound_line (hc : (N₀:ℝ)*|f 0| ≤ A ∧ (N₀:ℝ)*|f 1| ≤ B ∧ (N₀:ℝ)*|f ⬝ᵥ H.z| ≤ k)
    (ht : (l:ℝ) ≤ N₀*(f ⬝ᵥ H.v)) (hs : (N₀:ℝ)*|f ⬝ᵥ H.x| ≤ u) (p) :
    (N₀:ℝ)*orient p (U.value H f) ≤ U.useLine u k A B l p :=
  line_score h.hx h.base.hv h.base.hz h.det_z.1 h.stage.saved.1
    h.det_v.2.2.2 hc.2.2 hc.1 hc.2.1 ht hs p

theorem second_line (hf : f ∈ difference H .second) (ht : |H.x 1|-H.q ≤ f ⬝ᵥ H.v)
    (p) : (N₀:ℝ)*orient p (U.value H f) ≤ U.second p := by
  refine h.bound_line (h.base.second_caps hf) ?_ (h.two_valid.second_hi hf) p
  rw [Int.cast_sub]
  linarith only [h.hx.2.2.2.1,h.stage.q.2,mul_le_mul_of_nonneg_left ht (num tpos).le]

theorem star_line (hf : f ∈ difference H .star)
    (ht : |H.x 0|-H.q+3*H.r/2 ≤ f ⬝ᵥ H.v) (p) :
    (N₀:ℝ)*orient p (U.value H f) ≤ U.star p := by
  refine h.bound_line (h.base.star_caps hf) ?_ (h.two_valid.star_hi hf) p
  rw [Int.cast_add,Int.cast_sub]
  linarith only [h.hx.2.1.2.1,h.stage.q.2,three_down h.stage.r,
    mul_le_mul_of_nonneg_left ht (num tpos).le]

theorem free_line (hf : f ∈ difference H .first)
    (ht : |H.x 0|-H.q+H.r ≤ f ⬝ᵥ H.v) (p) :
    (N₀:ℝ)*orient p (U.value H f) ≤ U.free p := by
  refine h.bound_line (h.base.first_caps hf) ?_ (h.two_valid.first_hi hf) p
  rw [Int.cast_add,Int.cast_sub]
  linarith only [h.hx.2.1.2.1,h.stage.q.2,h.stage.r,mul_le_mul_of_nonneg_left ht (num tpos).le]

theorem final_g : (N₀:ℝ)*H.G ≤ U.G₃ := by
  obtain ⟨f,_,_,hf,hy,hl,ht,he⟩ := (terminalPair _ _ h.base.domain).2
  refine min_up h.second_g ?_
  simp only [Family.row,one_ne_zero,↓reduceIte,mul_zero,zero_div,add_zero] at hf hy hl ht
  rw [he,←score_gap h.hx U.S.w.v H.v]
  exact same_scores tpos (h.second_line hf hl) (h.second_line hy ht)

theorem final_f : (N₀:ℝ)*H.F ≤ U.F₃ := by
  obtain ⟨f,_,_,hf,hy,hl,ht,he⟩ := (terminalPair _ _ h.base.domain).1
  refine min_up h.second_f ?_
  rw [he,←score_gap h.hx U.S.w.v H.v]
  exact scores tpos (h.star_line hf hl) (h.free_line hy ht)

