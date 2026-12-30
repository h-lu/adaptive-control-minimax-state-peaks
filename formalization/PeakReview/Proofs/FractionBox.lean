module

public import PeakReview.Proofs.Fraction

/-! Exact interpretation of unreduced interval bounds and the two auxiliary maximum tests. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace FastBox

@[simp] theorem number0 : (0 : Fr).val = 0 := by rw [Fr.num]; norm_num
@[simp] theorem number1 : (1 : Fr).val = 1 := by rw [Fr.num]; norm_num
@[simp] theorem number2 : (2 : Fr).val = 2 := by rw [Fr.num]; norm_num
@[simp] theorem number3 : (3 : Fr).val = 3 := by rw [Fr.num]; norm_num
@[simp] theorem number4 : (4 : Fr).val = 4 := by rw [Fr.num]; norm_num
@[simp] theorem number5 : (5 : Fr).val = 5 := by rw [Fr.num]; norm_num
@[simp] theorem number6 : (6 : Fr).val = 6 := by rw [Fr.num]; norm_num
@[simp] theorem number7 : (7 : Fr).val = 7 := by rw [Fr.num]; norm_num
@[simp] theorem number8 : (8 : Fr).val = 8 := by rw [Fr.num]; norm_num
@[simp] theorem number10 : (10 : Fr).val = 10 := by rw [Fr.num]; norm_num
@[simp] theorem number16 : (16 : Fr).val = 16 := by rw [Fr.num]; norm_num
@[simp] theorem number17 : (17 : Fr).val = 17 := by rw [Fr.num]; norm_num
@[simp] theorem number20 : (20 : Fr).val = 20 := by rw [Fr.num]; norm_num
@[simp] theorem number25 : (25 : Fr).val = 25 := by rw [Fr.num]; norm_num
@[simp] theorem number33 : (33 : Fr).val = 33 := by rw [Fr.num]; norm_num
@[simp] theorem number49 : (49 : Fr).val = 49 := by rw [Fr.num]; norm_num
@[simp] theorem number50 : (50 : Fr).val = 50 := by rw [Fr.num]; norm_num
@[simp] theorem number53 : (53 : Fr).val = 53 := by rw [Fr.num]; norm_num
@[simp] theorem number81 : (81 : Fr).val = 81 := by rw [Fr.num]; norm_num
@[simp] theorem number100 : (100 : Fr).val = 100 := by rw [Fr.num]; norm_num
@[simp] theorem number203 : (203 : Fr).val = 203 := by rw [Fr.num]; norm_num
@[simp] theorem number249 : (249 : Fr).val = 249 := by rw [Fr.num]; norm_num
@[simp] theorem number250 : (250 : Fr).val = 250 := by rw [Fr.num]; norm_num
@[simp] theorem number500 : (500 : Fr).val = 500 := by rw [Fr.num]; norm_num
@[simp] theorem number617 : (617 : Fr).val = 617 := by rw [Fr.num]; norm_num
@[simp] theorem number2233 : (2233 : Fr).val = 2233 := by rw [Fr.num]; norm_num
@[simp] theorem number1000000 : (1000000 : Fr).val = 1000000 := by rw [Fr.num]; norm_num

def quad (x y a : Fr) : Fr :=
  let u := if y.p = y.n then a else min a (x/(2*y))
  u*(x-y*u)

def phi (x : Fr) : Fr := 1+x+(max 0 (x-1)*max 0 (x-1))/4

def ends (x y l g v budget : Fr) : Fr :=
  let value := fun z => z*x+y/max 1 (z+v)
  min budget (max (value (max l (min g (1-v)))) (value g))

@[simp] theorem val_zero (x : Fr) : x.val = 0 ↔ x.p = x.n := by
  rw [Fr.val,div_eq_zero_iff]
  simp [x.positive.ne',sub_eq_zero]

@[simp] theorem val_ite (p : Prop) [Decidable p] (x y : Fr) :
    (if p then x else y).val = if p then x.val else y.val := apply_ite Fr.val _ _ _

@[simp] theorem val_quad (x y a : Fr) :
    (quad x y a).val = quadraticQ x.val y.val a.val := by
  simp [quad,quadraticQ]

@[simp] theorem val_phi (x : Fr) : (phi x).val = phiQ x.val := by
  simp [phi,phiQ,sq]

@[simp] theorem val_ends (x y l g v b : Fr) :
    (ends x y l g v b).val = twoEnds x.val y.val l.val g.val v.val b.val := by
  simp [ends,twoEnds]

structure Span where
  l : ℕ
  h : ℕ
  d : ℕ
  pos : 0 < d

namespace Span

variable (x : Span)

def lo : Fr := ⟨x.l,0,x.d,x.pos⟩
def hi : Fr := ⟨x.h,0,x.d,x.pos⟩
def first : Span := ⟨2*x.l,x.l+x.h,2*x.d,Nat.mul_pos (by decide) x.pos⟩
def second : Span := ⟨x.l+x.h,2*x.h,2*x.d,Nat.mul_pos (by decide) x.pos⟩
def rat : QI := ⟨x.lo.val,x.hi.val⟩

theorem cut_first : x.first.rat = ⟨x.rat.lo,(x.rat.lo+x.rat.hi)/2⟩ := by
  simp only [first,rat,lo,hi,Fr.val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1 <;> ring

theorem cut_second : x.second.rat = ⟨(x.rat.lo+x.rat.hi)/2,x.rat.hi⟩ := by
  simp only [second,rat,lo,hi,Fr.val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1 <;> ring

theorem ordered (hx : x.l < x.h) : x.rat.lo < x.rat.hi := by
  simp only [rat,lo,hi,Fr.val,sub_zero,Nat.cast_zero]
  exact div_lt_div_of_pos_right (by exact_mod_cast hx) (by exact_mod_cast x.pos)

end Span

abbrev Rect (n : ℕ) := Fin n → Span

def read (c : Rect n) : QBox n := fun i => (c i).rat

