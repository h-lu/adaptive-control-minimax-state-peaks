module

public import PeakReview.Proofs.PressureBox
public import PeakReview.Proofs.LaneSweep

/-! The two projection inequalities for an endpoint, evaluated on all children at once. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp BatchOp

variable {i : Fin 32} {c t : Cell 9} {j : ℕ}


open Mesh.Pressure
namespace PressureTest

def take (x : Band n) (k : Number n) : Number n :=
  Number.choose (0 ≤ᵥ k) x.hi x.lo * k

def factor (p : Bool) (b : Band n) : Number n :=
  if p then -(max 0 b.lo) else b.hi

def push (p : Bool) (x y a b : Band n) (v : Number n) :=
  let d := factor p b
  1099511627776 <ᵥ x.hi*a.hi + take y d + 5242880 ∨ᵥ
  1099511627776 <ᵥ take x (a.hi.scale 2-1048576) + take y (d.scale 2-1048576) +
    v.scale 1048576 + 11534336

theorem take_val (x : Band n) (k : Number n) :
    (take x k).val j = takeHigh (x.get j) (k.val j) := by
  by_cases h : 0 ≤ k.val j <;> simp [take,takeHigh,h]

theorem factor_val (p : Bool) (b : Band n) : (factor p b).val j = coeff p (b.get j) := by
  simp only [factor,Number.val_cond,Number.val_flip,Number.val_max,val_0,coeff,hi_get,lo_get]

theorem push_ok {p : Bool} {x y a b : Band n} {v : Number n}
    (h : Pressure.test p (x.get j) (y.get j) (a.get j) (b.get j) (v.val j)) :
    (push p x y a b v).val j := by
  simp only [push,Test.val_either,Number.val_lt,Number.val_sum,Number.val_diff,Number.val_mul,
    take_val,Number.val_scale,factor_val]
  apply Bool.or_eq_true_iff.mpr
  exact h.imp (fun hh => decide_eq_true hh) (fun hh => decide_eq_true hh)

def cutoff (i : Fin 32) (s : Nine n) : Number n :=
  if i.val/8=2 then (3298534883328 : Number n).ceil (2097152-(s 8).lo+1)
  else (1099511627776 : Number n).ceil ((s 8).hi+1)

def atTop (i : Fin 32) (s : Nine n) (f : Bool) :=
  let z := cutoff i s
  let y := s (coord (!f))
  z ≤ᵥ y.hi ∧ᵥ push (Pressure.sign i) (s (coord f)) (y.raise z)
    (s (weight f)) (s (weight (!f))) (s 2).hi

theorem cutoff_val (i : Fin 32) (s : Nine n) :
    (cutoff i s).val j = capMin i (read9 s j) := by
  simp only [cutoff,Number.val_cond,Number.val_ceil,Number.val_sum,Number.val_diff,capMin,
    Pressure.area,Pressure.span]
  split <;> rfl

theorem atTop_ok {s : Nine n} {f : Bool} (h : Pressure.capped i (read9 s j) f) :
    (atTop i s f).val j := by
  unfold atTop
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨?_,push_ok ?_⟩
  · rw [Number.val_le,cutoff_val]
    exact decide_eq_true h.1
  rw [raise_val,cutoff_val]
  exact h.2


def lowArm (i : Fin 32) (s : Nine n) (f : Bool) :=
  let x := s (coord f)
  if i.val/8 = 2 then x.cap (1099511627776 / max 1 ((s 8).lo-1)) else x

def lowV (i : Fin 32) (s : Nine n) (f : Bool) :=
  let u := s (bif f then 2 else 3)
  if i.val/8 = 2 then u else u.cap (1048576+((s 8).hi+1).half)

theorem lowArm_val (i : Fin 32) (s : Nine n) (f : Bool) :
    (lowArm i s f).get j = baseArm i (read9 s j) f := by
  simp only [lowArm,cond_val,cap_val,Number.val_div,Number.val_max]
  rfl

theorem lowV_val (i : Fin 32) (s : Nine n) (f : Bool) :
    (lowV i s f).get j = baseV i (read9 s j) f := by
  simp only [lowV,cond_val,cap_val]
  rfl

def valid (i : Fin 32) (s : Nine n) (f : Bool) :=
  (lowArm i s f).order ∧ᵥ (lowV i s f).order

def active (i : Fin 32) (s : Nine n) (f : Bool) :=
  push (Pressure.sign i) (lowArm i s f) (lowArm i s (!f))
    (s (weight f)) (s (weight (!f))) (lowV i s true).hi

def atBase (i : Fin 32) (s : Nine n) :=
  valid i s true ∧ᵥ valid i s false ∧ᵥ (active i s true ∨ᵥ active i s false)

theorem atBase_ok {s : Nine n} (h : Pressure.base i (read9 s j)) : (atBase i s).val j := by
  obtain ⟨hv,f,hf⟩ := h
  have h₁ (k) : (valid i s k).val j := by
    apply Bool.and_eq_true_iff.mpr
    rw [order_val,order_val,lowArm_val,lowV_val]
    exact hv k
  have h₂ : (active i s f).val j := by
    apply push_ok
    rw [lowArm_val,lowArm_val,←hi_get,lowV_val]
    exact hf
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h₁ _,h₁ _⟩,Bool.or_eq_true_iff.mpr ?_⟩
  cases f
  · exact .inr h₂
  exact .inl h₂

def either (i : Fin 32) (s : Nine n) :=
  if Pressure.sign i then (atTop i s true ∨ᵥ atTop i s false) ∨ᵥ atBase i s else atBase i s

theorem enough_ok {s : Nine n} (h : enough i (read9 s j)) : (either i s).val j := by
  unfold either
  rcases h with ⟨hs,f,hf⟩|hb
  · rw [ite_eq_left hs]
    apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.or_eq_true_iff.mpr
    cases f
    · exact .inr (atTop_ok hf)
    exact .inl (atTop_ok hf)
  split
  · exact Bool.or_eq_true_iff.mpr (.inr (atBase_ok hb))
  exact atBase_ok hb

/-- Ignore inverted coordinates on rejected lanes. Every lane containing a
failure has ordered coordinates and contains a parameter at least one half. -/
def tidy (s : Nine n) : Nine n := fun k =>
  let v := (s k).clean
  if k = 8 then ⟨v.lo,max 524288 v.hi⟩ else v

theorem tidy_eq {s : Nine n} (hi : Mesh.Normal.middle i) (h : Depth.Risk i (read9 s j)) :
    read9 (tidy s) j = read9 s j := by
  obtain ⟨t,ht,hc,_⟩ := h
  funext k
  have ho : ordered ((s k).get j) :=
    decide_eq_true ((hc k).1.trans ((hc k).2.1.trans (hc k).2.2))
  simp only [read9,tidy,cond_val]
  split
  next hk =>
    subst k
    have hh : (524288 : ℤ) ≤ ((s 8).get j).hi :=
      (frameQ hi (pointRoot ht)).1.trans ((hc 8).2.1.trans (hc 8).2.2)
    change ZI.mk (((s 8).clean.get j).lo) (Number.val (max 524288 (s 8).clean.hi) j) = _
    rw [Number.val_max,←hi_get,(s 8).keep ho]
    rw [max_eq_right (show (524288 : Number n).val j ≤ _ from hh)]
  exact (s k).keep ho

end PressureTest

def pressureRule (i : Fin 32) (hi : Mesh.Normal.middle i) : Retain i where
  test := fun s => PressureTest.either i (PressureTest.tidy s)
  sound := by
    intro n s j h
    apply PressureTest.enough_ok
    rw [PressureTest.tidy_eq hi h]
    exact Pressure.box hi h

