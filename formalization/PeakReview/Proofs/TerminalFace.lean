module

public import PeakReview.Proofs.MarginPath

/-! Any reachable failed split must have an active projection at the first ray. Near the reciprocal cap the sign of that projection is forced. -/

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


def weighted (s : Bool) (t : Cell 9) := item s t * rate s t

def Push (i : Fin 32) (s : Bool) (t : Cell 9) :=
  N₀ * rad t < weighted s t - (if sign i then weighted (!s) t else -(weighted (!s) t)) + 5*N₀

def AtCap (i : Fin 32) (s : Bool) (t : Cell 9) :=
  area i ≤ (span i (t 8)+1)*item s t

theorem pointRoot (ht : Endpoint i t) : subcell (termRoot i) t := by
  obtain ⟨c,hc,he,_⟩ := ht
  exact sub_trans (reached hc).1 (subTerm he)

theorem pressure (hi : middle i) (ht : Endpoint i t) : ∃ s, Push i s t := by
  by_contra! h
  obtain ⟨s,hs⟩ : ∃ s, Eligible i s t := by
    rcases le_total (item true t) (item false t) with h|h
    · exact ⟨true,.inl h⟩
    exact ⟨false,.inl h⟩
  have hf : Free i s true t := by
    constructor
    · intro he
      have hw := le_of_not_gt (h (!s))
      rw [Bool.not_not,ite_eq_left he] at hw
      exact hw
    intro _
    exact le_of_not_gt (h s)
  exact Bool.noConfusion (edge_room hi ht hs hf).2

theorem min_cap (hi : middle i) (ht : Endpoint i t) (h : AtCap i s t) :
    large i ≤ item s t := by
  by_contra! ha
  have hv := (spanRange hi (pointRoot ht)).2
  have hp := spanPos hi (pointRoot ht)
  have he : (span i (t 8)+1)*item s t ≤ (span i (t 8)+1)*(large i-1) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hn : 0 ≤ large i-1 := by unfold large; split <;> decide
  have h₀ := mul_le_mul_of_nonneg_right (add_le_add_left hv 1) hn
  have hc : (widthBound i+1)*(large i-1) < area i := by
    unfold widthBound large area;split <;> decide
  exact hc.not_ge ((h.trans he).trans h₀)

theorem arm_range (hi : middle i) (ht : Endpoint i t) (s : Bool) :
    item s t ≤ 4*span i (t 8) := by
  have h₀ := (pointRoot ht) (coord s)
  have h₁ := (spanRange hi (pointRoot ht)).1
  have h₂ : (termRoot i (coord s)).hi ≤ 4*(span i (t 8)) := by
    rcases hi with hd|hd
    · have h : (termRoot i (coord s)).hi = 2*N₀ := by
        cases s <;> unfold termRoot <;> rw [hd] <;> rfl
      rw [h];unfold tScale at *;omega
    have h : (termRoot i (coord s)).hi ≤ 2516583 := by
      cases s <;> unfold termRoot <;> rw [hd] <;> decide
    have hq := frameQ (.inr hd) (pointRoot ht)
    rw [span,ite_eq_left hd]
    unfold tScale at *;omega
  exact h₀.2.1.trans (h₀.2.2.trans h₂)

theorem touches_cap (hi : middle i) (ht : Endpoint i t) (h : AtCap i s t) :
    sign i ∧ Push i (!s) t := by
  have hu := arm_range hi ht s
  have hp := spanPos hi (pointRoot ht)
  have h₀ : cap i (t 8) ≤ item s t+4 := by
    unfold cap
    have hh : area i ≤ (item s t+4)*span i (t 8) := by
      unfold AtCap at h
      linarith only [hu,h]
    have h₁ : -(item s t+4) ≤ -(area i) / span i (t 8) :=
      (Int.le_ediv_iff_mul_le hp).mpr (by rw [neg_mul];exact neg_le_neg hh)
    unfold roundUp
    omega
  have hn : ¬ Free i s false t := by
    intro he
    have hh := (edge_room hi ht (.inr (min_cap hi ht h)) he).1
    omega
  by_contra he
  apply hn
  constructor
  · intro hs
    have hh := le_of_not_gt (show ¬Push i (!s) t from fun h => he ⟨hs,h⟩)
    rw [Bool.not_not,ite_eq_left hs] at hh
    exact hh
  exact fun e => Bool.noConfusion e

theorem dichotomy (hi : middle i) (ht : Endpoint i t) :
    (∃ s, AtCap i s t ∧ sign i ∧ Push i (!s) t) ∨
    ((if i.val / 8 = 2 then
        ((t 8).hi-1)*max (t 0).hi (t 1).hi ≤ N₀*N₀
      else 2*(max (t 2).hi (t 3).hi-N₀) ≤ (t 8).lo+1) ∧ ∃ s, Push i s t) := by
  by_cases ha : ∃ s, AtCap i s t
  · obtain ⟨s,h⟩ := ha
    exact .inl ⟨s,h,touches_cap hi ht h⟩
  have hno : ¬area i ≤ (span i (t 8)+1)*lower (initZ i t) := by
    intro hh
    apply ha
    unfold lower at hh
    rcases max_choice (initZ i t).x.lo (initZ i t).y.lo with h|h
    · rw [h] at hh;exact ⟨true,hh⟩
    rw [h] at hh;exact ⟨false,hh⟩
  refine .inr ⟨?_,pressure hi ht⟩
  split
  next hd =>
    rw [area,span,ite_eq_left hd,ite_eq_left hd] at hno
    exact (faceTwo hd (ht.all 8)).resolve_left hno
  next hd =>
    rw [area,span,ite_eq_right hd,ite_eq_right hd] at hno
    exact (faceOne (hi.resolve_right hd) (ht.all 8)).resolve_left hno

