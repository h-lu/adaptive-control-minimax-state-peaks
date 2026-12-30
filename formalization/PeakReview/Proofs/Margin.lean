module

public import PeakReview.Proofs.LaneFace

/-! Protection of a five-unit one-sided margin around a fixed point during an interval contraction. -/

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


def Bound (x : ℤ) (u : ZI) := u.lo ≤ x ∧ x ≤ u.hi

theorem Bound.up (hx : Bound x X) (h : sub Y X) : Bound x Y :=
  ⟨h.1.trans hx.1,hx.2.trans h.2⟩

def Valid (x : ℤ) (u : ZI) := 0 ≤ u.lo ∧ Bound x u

theorem Valid.nonneg (h : Valid x X) : 0 ≤ x := h.1.trans h.2.1

theorem Valid.prodLo (hx : Valid x X) (ha : Valid a A) :
    X.lo*A.lo ≤ x*a := mul_le_mul hx.2.1 ha.2.1 ha.1 hx.nonneg

theorem Valid.prodHi (hx : Valid x X) (ha : Valid a A) :
    x*a ≤ X.hi*A.hi :=
  mul_le_mul hx.2.2 ha.2.2 ha.nonneg (hx.nonneg.trans hx.2.2)

theorem le_round {v u : ℤ} (ha : 0 < a) (h : v*a ≤ u) :
    v ≤ roundUp u a :=
  le_of_mul_le_mul_right (h.trans (outward u a ha).2.2.2) ha

theorem floor_le_of {v u : ℤ} (ha : 0 < a) (h : u ≤ v*a) :
    u/a ≤ v :=
  le_of_mul_le_mul_right ((outward u a ha).1.trans h) ha

/-- When the second flag is off only the lower margin is required. -/
structure Loose (s f : Bool) (x w a b m : ℤ) : Prop where
  left : s → w*b - x*a + 5*N₀ ≤ N₀*m
  right : f → x*a - (if s then w*b else -(w*b)) + 5*N₀ ≤ N₀*m

structure Keeps (f : Bool) (x : ℤ) (X Y : ZI) : Prop where
  left : X.lo ≤ x-5 → Y.lo ≤ x-5
  right : f → x+5 ≤ X.hi → x+5 ≤ Y.hi

theorem Keeps.refl (f : Bool) (x : ℤ) (u : ZI) : Keeps f x u u :=
  ⟨id,fun _ => id⟩

theorem Keeps.trans (h : Keeps f x X Y) (e : Keeps f x Y Z) : Keeps f x X Z :=
  ⟨fun hx => e.left (h.left hx),fun hf hx => e.right hf (h.right hf hx)⟩

theorem narrow_lo (hx : Valid x X) (hw : Valid w Y) (ha : Valid a A) (hb : Valid b B)
    (hu : a ≤ N₀) (hm : m ≤ r) (hl : Loose s f x w a b m) (hh : X.lo ≤ x-5) :
    (narrowI N₀ X A Y B s r).lo ≤ x-5 := by
  have h : (if s ∧ 0 < A.hi then raiseI X ((Y.lo*B.lo-N₀*r)/A.hi) else X).lo ≤ x-5 := by
    split
    next he =>
      refine max_le hh (floor_le_of he.2 ?_)
      have hxr : (x-5)*a ≤ (x-5)*A.hi :=
        mul_le_mul_of_nonneg_left ha.2.2 (hx.1.trans hh)
      have hm' := mul_le_mul_of_nonneg_left hm (by decide : 0 ≤ N₀)
      linarith only [hw.prodLo hb,hu,hl.left he.1,hxr,hm']
    exact hh
  unfold narrowI
  dsimp only
  split <;> exact h

theorem narrow_hi (hx : Valid x X) (hw : Valid w Y) (ha : Valid a A) (hb : Valid b B)
    (hu : a ≤ N₀) (hm : m ≤ r) (hl : Loose s f x w a b m)
    (hf : f) (hh : x+5 ≤ X.hi) :
    x+5 ≤ (narrowI N₀ X A Y B s r).hi := by
  have h : x+5 ≤ (if s ∧ 0 < A.hi then raiseI X ((Y.lo*B.lo-N₀*r)/A.hi) else X).hi := by
    split <;> exact hh
  unfold narrowI
  dsimp only
  split
  next he =>
    refine le_min h (le_round he ?_)
    have ht : (x+5)*A.lo ≤ (x+5)*a :=
      mul_le_mul_of_nonneg_left ha.2.1 (by have := hx.nonneg;omega)
    have ht' : (if s then w*b else -(w*b)) ≤ (if s then Y.hi*B.hi else -(Y.lo*B.lo)) := by
      split
      · exact hw.prodHi hb
      exact neg_le_neg (hw.prodLo hb)
    have hm' := mul_le_mul_of_nonneg_left hm (by decide : 0 ≤ N₀)
    linarith only [hu,hl.right hf,ht,ht',hm']
  exact h

theorem narrow_keeps (hx : Valid x X) (hw : Valid w Y) (ha : Valid a A) (hb : Valid b B)
    (hu : a ≤ N₀) (hm : m ≤ r) (hl : Loose s f x w a b m) :
    Keeps f x X (narrowI N₀ X A Y B s r) :=
  ⟨narrow_lo hx hw ha hb hu hm hl,narrow_hi hx hw ha hb hu hm hl⟩

