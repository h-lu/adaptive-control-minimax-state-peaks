module

public import PeakReview.Proofs.TerminalFace

/-! Eliminating the unknown point in the projection estimate. Both the unit radius and the radius depending on the two Z coordinates are kept. -/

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


def takeHigh (p : ZI) (k : ℤ) := (if 0 ≤ k then p.hi else p.lo)*k

def coeff (pos : Bool) (b : ZI) := if pos then -(max 0 b.lo) else b.hi

def test (pos : Bool) (X Y A B : ZI) (v : ℤ) : Prop :=
  let d := coeff pos B
  N₀*N₀ < X.hi*A.hi+takeHigh Y d+5*N₀ ∨
  N₀*N₀ < takeHigh X (2*A.hi-N₀)+takeHigh Y (2*d-N₀)+N₀*v+11*N₀

theorem take_upper (hx : Bound x X) (r : ℤ) : x*r ≤ takeHigh X r := by
  unfold takeHigh
  split
  next h => exact mul_le_mul_of_nonneg_right hx.2 h
  next h => exact mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge h)

theorem in_box (hi : middle i) (ht : Endpoint i t) (s : Bool) :
    0 ≤ item s t ∧ 0 ≤ rate s t ∧ rate s t ≤ N₀ := by
  obtain ⟨ha,_,_,_,_,_,_,h₁,h₂,_⟩ := root_limits i hi
  have hh := pointRoot ht
  refine ⟨(ha _).trans (hh _).1,(ha _).trans (hh _).1,?_⟩
  have hu : (termRoot i (weight s)).hi = N₀ := by cases s <;> assumption
  exact (hh _).2.1.trans ((hh _).2.2.trans_eq hu)

theorem valid_test {v : ℤ} (hi : middle i) (ht : Endpoint i t) (hp : Push i s t)
    (hx : Bound (item s t) X) (hw : Bound (item (!s) t) Y)
    (ha : Bound (rate s t) A) (hb : Bound (rate (!s) t) B)
    (hv : (t 2).lo ≤ v) : test (sign i) X Y A B v := by
  have hx₀ := in_box hi ht s
  have hw₀ := in_box hi ht (!s)
  have hd : -(if sign i then weighted (!s) t else -(weighted (!s) t)) ≤
      item (!s) t*coeff (sign i) B := by
    unfold coeff weighted
    split
    · rw [mul_neg]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (max_le hw₀.2.1 hb.1) hw₀.1)
    rw [neg_neg];exact mul_le_mul_of_nonneg_left hb.2 hw₀.1
  have he := mul_le_mul_of_nonneg_left ha.2 hx₀.1
  have hs : N₀*rad t < item s t*A.hi + item (!s) t*coeff (sign i) B + 5*N₀ := by
    refine hp.trans_le ?_
    rw [sub_eq_add_neg]
    exact add_le_add_left (add_le_add he hd) _
  unfold test
  dsimp only
  rcases min_choice N₀ ((N₀+(t 0).lo+(t 1).lo-(t 2).lo)/2) with hm|hm
  · left
    have hm' : rad t = N₀ := hm
    rw [hm'] at hs
    exact hs.trans_le (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right hx.2
      (hx₀.2.1.trans ha.2)) (take_upper hw _)) _)
  right
  have hu : item s t+item (!s) t = (t 0).lo+(t 1).lo := by
    cases s
    · exact add_comm ..
    rfl
  have hl : N₀ + item s t+item (!s) t - v ≤ 2*rad t+1 := by
    unfold rad;omega
  have hv' := mul_le_mul_of_nonneg_left hl (by decide : 0 ≤ N₀)
  linarith only [hs,hv',take_upper hx (2*A.hi-N₀),take_upper hw (2*coeff (sign i) B-N₀)]

