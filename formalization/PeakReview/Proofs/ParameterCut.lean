module

public import PeakReview.Proofs.ZEntry

/-! Quantitative separation furnished by a maximal-width bisection. Even after passing to the smaller half of the parameter interval, a lower endpoint cannot be trapped against the reciprocal cap. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Pressure

open Check E7 Depth Mesh.Normal
local notation "N₀" => tScale

variable {i : Fin 32} {c t u y : Cell 9} {P Q R : Ray} {A B X Y Z C D : ZI}
  {a b x w r m lo hi : ℤ} {s f : Bool}


def widthBound (i : Fin 32) := if i.val / 8 = 2 then 3*N₀/2 else 3*N₀/4

theorem frameQ (hi : middle i) (hc : subcell (termRoot i) c) :
    N₀/2 ≤ (c 8).lo ∧ (c 8).lo ≤ (c 8).hi ∧ (c 8).hi ≤ 3*N₀/4 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hq,hq'⟩ := root_limits i hi
  exact ⟨hq ▸ (hc 8).1,(hc 8).2.1,(hc 8).2.2.trans_eq hq'⟩

theorem spanRange (hi : middle i) (hc : subcell (termRoot i) c) :
    N₀/2 ≤ span i (c 8) ∧ span i (c 8) ≤ widthBound i := by
  obtain ⟨h₁,h₂,h₃⟩ := frameQ hi hc
  dsimp only [span,widthBound]
  unfold tScale at *
  split <;> omega

theorem spanPos (hi : middle i) (hc : subcell (termRoot i) c) : 0 < span i (c 8) :=
  (show 0 < N₀/2 by decide).trans_le (spanRange hi hc).1

theorem width_sq (i : Fin 32) : widthBound i * widthBound i < area i ∧ 100 < widthBound i := by
  unfold widthBound area; split <;> decide

theorem initial_gap (hi : middle i) (hc : subcell (termRoot i) c) :
    widthBound i+1 ≤ cap i (c 8) := by
  obtain ⟨h,h₀⟩ := width_sq i
  have h₁ := (mul_le_mul_of_nonneg_left (spanRange hi hc).2 (by omega : 0 ≤ widthBound i)).trans_lt h
  have h₂ := (outward (area i) _ (spanPos hi hc)).2.2.2
  have := lt_of_mul_lt_mul_right (h₁.trans_le h₂) (spanPos hi hc).le
  unfold cap;omega

theorem new_gap (hi : middle i) (hc : subcell (termRoot i) u)
    (ha : x-5 < a)
    (he : 0 < a → span i (u 8)+10 ≤ roundUp (area i) a) :
    x+5 ≤ cap i (u 8) := by
  by_cases h : x+4 ≤ widthBound i
  · have := initial_gap hi hc;omega
  obtain ⟨hs,hw⟩ := spanRange hi hc
  have h₀ := (width_sq i).2
  have h₁ : 0 < a := by omega
  have h₂ := mul_le_mul_of_nonneg_right (show span i (u 8)+9 ≤ roundUp (area i) a-1 by
    have := he h₁; omega) h₁.le
  have h₃ := h₂.trans_lt (outward (area i) a h₁).2.2.1
  have ha₁ : x+4 ≤ a+8 := by omega
  have he' : (x+4)*span i (u 8) ≤ (span i (u 8)+9)*a := by
    have ht := mul_le_mul_of_nonneg_right ha₁ (spanPos hi hc).le
    have hp : 8*span i (u 8) ≤ 9*a := by omega
    linarith only [ht,hp]
  have hn := (outward (area i) _ (spanPos hi hc)).2.2.2
  have := lt_of_mul_lt_mul_right ((he'.trans_lt h₃).trans_le hn) (spanPos hi hc).le
  unfold cap;omega

theorem child_cost {j : Fin 9} (hy : CutTo y u j) (hw : ¬Depth.narrow W 250 u) :
    250 < W j * (2*length (u j)+1) := by
  have hm := mul_le_mul_of_nonneg_left hy.lower (w_pos j).le
  apply lt_of_lt_of_le _ hm
  by_contra! hl
  apply hw
  intro k
  have hh := mul_le_mul_of_nonneg_left
    (sub_le_sub (hy.contained k).2.2 (hy.contained k).1) (w_pos k).le
  exact hh.trans ((hy.best k).trans hl)

theorem cutQ (hy : CutTo y u 8) (hw : ¬Depth.narrow W 250 u) : 10 ≤ length (u 8) := by
  have h := child_cost hy hw
  change 250 < 12 * (2*length (u 8)+1) at h
  omega

theorem cutZ (hy : CutTo y u (coord s)) (hw : ¬Depth.narrow W 250 u) :
    42 ≤ length (u (coord s)) := by
  have h := child_cost hy hw
  have hh : W (coord s) = 3 := by cases s <;> rfl
  rw [hh] at h
  omega

theorem cut_gap (hi : middle i) (hc : subcell (termRoot i) u)
    (e : Entry i c P (y 8)) (hy : CutTo y u 8) (hw : ¬Depth.narrow W 250 u)
    (ha : x-5 < (c (coord s)).lo) :
    x+5 ≤ cap i (u 8) := by
  apply new_gap hi hc ha
  intro h
  apply le_trans _ (e.dual s h)
  have ht := cutQ hy hw
  have hh := hy.contained 8
  unfold length at *
  unfold span
  split <;> omega

