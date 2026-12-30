module

public import PeakReview.Proofs.FastMagnitude

/-! One projection cut. A negative proposed upper endpoint is tested before any unsigned conversion. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def floor0 (v a w b : Band) (s : Bool) (c : ℕ) : ℕ :=
  bif s then big v.l (((w.l *ₙ b.l) -ₙ c) /ₙ a.h) else v.l

def ceiling (v a w b : Band) (s : Bool) (c : ℕ) : ℕ :=
  bif Nat.beq a.l 0 then v.h
  else small v.h (up (bif s then c +ₙ w.h *ₙ b.h else c -ₙ w.l *ₙ b.l) a.l)

def trim (v a w b : Band) (s : Bool) (c : ℕ) : Band :=
  ⟨floor0 v a w b s c, ceiling v a w b s c⟩

def viable (a w b : Band) (s : Bool) (c : ℕ) : Bool :=
  s || Nat.beq a.l 0 || Nat.blt (w.l *ₙ b.l) (c +ₙ a.l)

variable (v a w b : Band) (s : Bool) (N r : ℕ)

theorem lower_eq :
    (if s ∧ 0 < a.val.hi then raiseI v.val ((w.val.lo*b.val.lo-N*r)/a.val.hi)
       else v.val) = ZI.mk (floor0 v a w b s (N *ₙ r)) v.h := by
  cases s
  · rfl
  simp only [floor0,Bool.cond_true,big_nat,Band.val,true_and,raiseI,Nat.cast_max,
    cast_div,cast_sub,Nat.mul_eq,Nat.cast_mul,div_floor0 _ (Int.natCast_nonneg _)]
  split
  · congr 1; omega
  next hn =>
    have he : a.h = 0 := by omega
    simp [he]

theorem nonneg_quot {m : ℤ} {d : ℕ} (hp : 0 < d) (hh : 0 ≤ roundUp m d) :
    -m < (d:ℤ) := by
  have hc := Int.ediv_le_iff_le_mul (x := -m) (y := 0) (by omega : 0 < (d:ℤ))
  rw [roundUp,neg_nonneg] at hh
  simpa using hc.mp hh

theorem trim_eq (h : ordered (narrowI N v.val a.val w.val b.val s r)) :
    narrowI N v.val a.val w.val b.val s r = (trim v a w b s (N *ₙ r)).val ∧
    viable a w b s (N *ₙ r) := by
  simp only [narrowI,lower_eq,ordered,decide_eq_true_eq] at h ⊢
  by_cases ha : a.l = 0
  · simp [trim,Band.val,ha,ceiling,viable]
  have ha' : 0 < (a.l:ℤ) := by omega
  rw [ite_eq_left (show 0 < a.val.lo from ha')] at h ⊢
  cases s with
  | true =>
    simp [trim,Band.val,ceiling,viable,ha,Bool.cond_eq_ite,capI]
  | false =>
    have hh : 0 ≤ roundUp ((N:ℤ)*r+ -(w.val.lo*b.val.lo)) a.val.lo :=
      le_trans (Int.natCast_nonneg _) (le_trans h (min_le_right _ _))
    have hx := nonneg_quot (Nat.pos_of_ne_zero ha) (m := (N:ℤ)*r+ -(w.val.lo*b.val.lo)) hh
    have ht : w.l*b.l < N*r + a.l := by
      apply Int.ofNat_lt.mp
      simp only [Band.val,Int.natCast_mul,Int.natCast_add] at *
      omega
    simp only [Band.val] at hh
    simp [trim,capI,Band.val,ceiling,viable,ha,ht,Bool.cond_eq_ite]
    rw [← Nat.sub_eq,cast_sub,Int.natCast_mul,Int.natCast_mul,up_floor0 _ (Int.natCast_nonneg _),sub_eq_add_neg,max_eq_right hh]

