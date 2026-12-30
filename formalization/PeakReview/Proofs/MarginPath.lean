module

public import PeakReview.Proofs.LimitMargin

/-! Propagation of one-sided room through each genuine split. A parameter cut uses the dual reciprocal inequality from the same parent. -/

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


def Space (i : Fin 32) (s f : Bool) (x : ℤ) (c : Cell 9) : Prop :=
  (c (coord s)).lo ≤ x-5 ∨
    (x+5 ≤ cap i (c 8) ∧ (f → x+5 ≤ (c (coord s)).hi))

theorem basic_space (hi : middle i) (s f : Bool) (x : ℤ) :
    Space i s f x (termRoot i) := by
  have hz : (termRoot i (coord s)).lo = 0 ∧ 100 ≤ (termRoot i (coord s)).hi := by
    rcases hi with h|h <;> cases s <;> unfold termRoot <;> rw [h] <;> decide
  have h₁ := initial_gap hi (input_root i)
  have h₂ := (width_sq i).2
  unfold Space
  by_cases h : 5 ≤ x
  · exact .inl (by omega)
  exact .inr ⟨by omega,fun _ => by omega⟩

theorem Trace.protect (h : Trace i c y P Q R A B r) (hi : middle i) (hc : Reached i c)
    (hu : subcell c y) (ht : subcell y t) (ha : Eligible i s t) (he : Free i s f t) :
    (c (coord s)).lo ≤ item s t - 5 → (y (coord s)).lo ≤ item s t - 5 :=
  fun e => (h.margins hi (reached hc).1 hu ht he).left (h.keepLo hi hc ht ha e)

theorem Trace.retain (h : Trace i c y P Q R A B r) (hi : middle i) (hc : Reached i c)
    (hu : subcell c y) (ht : subcell y t) (ha : Eligible i s t) (he : Free i s f t)
    (hs : Space i s f (item s t) c) :
    Space i s f (item s t) y := by
  rcases hs with hl|⟨hk,hr⟩
  · exact .inl (h.protect hi hc hu ht ha he hl)
  right
  constructor
  · obtain ⟨_,hv⟩ := h.start
    rw [cap,(at_start hi hv).fixed]
    exact hk
  intro hf
  apply (h.margins hi (reached hc).1 hu ht he).right hf
  rw [h.keepHi hi s]
  exact le_min (hr hf) hk

theorem next_space {j : Fin 9} (h : Trace i c y P Q R A B r)
    (hi : middle i) (hc : Reached i c) (hu : subcell c y) (ht : subcell y t)
    (ha : Eligible i s t) (he : Free i s f t)
    (hy : CutTo y u j) (hw : ¬ Depth.narrow W 250 u) (hs : Space i s f (item s t) y) :
    Space i s f (item s t) u := by
  by_cases hl : (u (coord s)).lo ≤ item s t-5
  · exact .inl hl
  right
  by_cases hj : coord s = j
  · subst j
    have hv := cutZ hy hw
    unfold length at hv
    have hb := h.final_cap hi s
    have hh := (hy.contained (coord s)).2.2
    rw [hy.other 8 (by cases s <;> decide)]
    exact ⟨by omega,fun _ => by omega⟩
  rw [hy.other _ hj] at hl ⊢
  obtain ⟨hk,hr⟩ := hs.resolve_left hl
  refine ⟨?_,hr⟩
  by_cases hj' : 8 = j
  · subst j
    have hp := mt (h.protect hi hc hu ht ha he) hl
    obtain ⟨_,hv⟩ := h.start
    exact cut_gap hi (sub_trans (sub_trans (reached hc).1 hu) hy.contained)
      (at_start hi hv) hy hw (lt_of_not_ge hp)
  rw [hy.other _ hj']
  exact hk

theorem space_path (hi : middle i) (he : Free i s f t) (ha : Eligible i s t)
    (hc : Reached i c) (ht : subcell c t) : Space i s f (item s t) c := by
  induction hc with
  | root => exact basic_space hi s f (item s t)
  | @cut c y u j hc hy hs hw ih =>
    obtain ⟨_,_,_,_,_,_,h⟩ := trace hy
    have h₀ := subTerm hy
    have h₁ := sub_trans hs.contained ht
    have h₂ := ih (sub_trans h₀ h₁)
    exact next_space h hi hc h₀ h₁ ha he hs hw (h.retain hi hc h₀ h₁ ha he h₂)

theorem edge_room (hi : middle i) (h : Endpoint i t) (ha : Eligible i s t)
    (he : Free i s f t) : item s t+5 ≤ cap i (t 8) ∧ f = false := by
  obtain ⟨c,hc,hy,hn⟩ := h
  obtain ⟨_,_,_,_,_,_,g⟩ := trace hy
  have hc' := subTerm hy
  have ht : subcell t t := fun k => ⟨le_rfl,(hc' k).2.1,le_rfl⟩
  have h₀ := g.retain hi hc hc' ht ha he (space_path hi he ha hc hc')
  have hm := hn (coord s)
  have hh : W (coord s) = 3 := by cases s <;> rfl
  rw [Depth.cost,hh,length] at hm
  unfold Space item at h₀
  rcases h₀ with h₀|⟨hp,hw⟩
  · omega
  refine ⟨hp,?_⟩
  cases f
  · rfl
  have := hw rfl
  omega

