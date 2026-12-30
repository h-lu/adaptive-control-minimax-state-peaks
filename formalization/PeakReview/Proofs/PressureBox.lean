module

public import PeakReview.Proofs.PressureLimit

/-! The two possible parameter boundaries give separate tightened intervals for testing the surviving sign. -/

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


def capMin (i : Fin 32) (c : Cell 9) := roundUp (area i) (span i ⟨(c 8).hi,(c 8).lo⟩+1)

def capped (i : Fin 32) (c : Cell 9) (s : Bool) : Prop :=
  let y := c (coord (!s))
  let z := capMin i c
  z ≤ y.hi ∧ test (sign i) (c (coord s)) (raiseI y z) (c (weight s)) (c (weight (!s))) (c 2).hi

def baseArm (i : Fin 32) (c : Cell 9) (s : Bool) :=
  if i.val/8 = 2 then capI (c (coord s)) (N₀*N₀/max 1 ((c 8).lo-1)) else c (coord s)

def baseV (i : Fin 32) (c : Cell 9) (s : Bool) :=
  let u := c (bif s then 2 else 3)
  if i.val/8 = 2 then u else capI u (N₀+((c 8).hi+1)/2)

def base (i : Fin 32) (c : Cell 9) : Prop :=
  (∀ s, ordered (baseArm i c s) ∧ ordered (baseV i c s)) ∧
    ∃ s, test (sign i) (baseArm i c s) (baseArm i c (!s))
      (c (weight s)) (c (weight (!s))) (baseV i c true).hi

def enough (i : Fin 32) (c : Cell 9) : Prop :=
  (sign i ∧ ∃ s, capped i c s) ∨ base i c

theorem lower_in (h : subcell c t) (k) : Bound (t k).lo (c k) :=
  ⟨(h k).1,(h k).2.1.trans (h k).2.2⟩

theorem high_cap (hi : middle i) (ht : Endpoint i t) (hc : subcell c t)
    (ha : AtCap i s t) : capMin i c ≤ item s t := by
  have he : span i (t 8) ≤ span i ⟨(c 8).hi,(c 8).lo⟩ := by
    have := hc 8
    simp only [span];split <;> omega
  have hh := (spanPos hi (pointRoot ht)).trans_le he
  have hu := ha.trans (mul_le_mul_of_nonneg_right (add_le_add_left he 1) (in_box hi ht s).1)
  have hf : -item s t ≤ -(area i) / (span i ⟨(c 8).hi,(c 8).lo⟩+1) := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0 < span i ⟨(c 8).hi,(c 8).lo⟩+1)).mpr
    rw [neg_mul,mul_comm];exact neg_le_neg hu
  unfold capMin roundUp
  omega

theorem cap_box (hi : middle i) (ht : Endpoint i t) (hc : subcell c t)
    (ha : AtCap i s t) (hp : Push i (!s) t) : capped i c (!s) := by
  have hu := high_cap hi ht hc ha
  have h : Bound (item s t) (c (coord s)) := lower_in hc _
  have hw : Bound (item s t) (raiseI (c (coord s)) (capMin i c)) :=
    ⟨max_le h.1 hu,h.2⟩
  unfold capped
  dsimp only
  refine ⟨by rw [Bool.not_not];exact hu.trans h.2, valid_test hi ht hp
    (lower_in hc _) ?_ (lower_in hc _) (lower_in hc _) (lower_in hc _).2⟩
  rw [Bool.not_not]; exact hw

theorem base_bound (hi : middle i) (ht : Endpoint i t) (hc : subcell c t)
    (h : if i.val / 8 = 2 then ((t 8).hi-1)*max (t 0).hi (t 1).hi ≤ N₀*N₀
      else 2*(max (t 2).hi (t 3).hi-N₀) ≤ (t 8).lo+1) (s : Bool) :
    Bound (item s t) (baseArm i c s) ∧ Bound (t (bif s then 2 else 3)).lo (baseV i c s) := by
  have hq := hc 8
  have ha : Bound (item s t) (c (coord s)) := lower_in hc _
  have hv := lower_in hc (bif s then 2 else 3)
  unfold baseArm baseV
  split at h
  next hd =>
    simp only [hd,ite_true]
    refine ⟨⟨ha.1,le_min ha.2 ?_⟩,hv⟩
    have hp := frameQ hi (pointRoot ht)
    have hn : 0 < max 1 ((c 8).lo-1) := by omega
    have hm : max 1 ((c 8).lo-1) ≤ (t 8).hi-1 := by unfold tScale at hp;omega
    have hx : item s t ≤ max (t 0).hi (t 1).hi := by
      cases s
      · exact (hc 1).2.1.trans (le_max_right _ _)
      exact (hc 0).2.1.trans (le_max_left _ _)
    rw [Int.le_ediv_iff_mul_le hn,mul_comm]
    exact (mul_le_mul hm hx (in_box hi ht s).1 (hn.le.trans hm)).trans h
  next hd =>
    simp only [ite_eq_right hd]
    refine ⟨ha,hv.1,le_min hv.2 ?_⟩
    have hx := hc 2
    have hy := hc 3
    cases s <;> dsimp only [Bool.cond_true,Bool.cond_false] <;> omega

theorem box (hi : middle i) (hr : Risk i c) : enough i c := by
  obtain ⟨t,ht,hc,_⟩ := hr
  rcases dichotomy hi ht with ⟨s,ha,hs,hp⟩|⟨hb,s,hp⟩
  · exact .inl ⟨hs,!s,cap_box hi ht hc ha hp⟩
  right
  have hv := base_bound hi ht hc hb
  refine ⟨fun k => ?_,s,valid_test hi ht hp (hv s).1 (hv _).1 (lower_in hc _) (lower_in hc _)
    (hv true).2.2⟩
  obtain ⟨⟨a,b⟩,c,d⟩ := hv k
  exact ⟨decide_eq_true (a.trans b),decide_eq_true (c.trans d)⟩

