module

public import PeakReview.Proofs.QuickDet

/-! Integer offsets commute with both directions of outward rounding at any positive denominator. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def shift (k : ℕ) (x : ℤ) : ℤ := max 0 (k+x)
def translated (k : ℕ) (i : ZI) : ZI := ⟨shift k i.lo,shift k i.hi⟩

theorem moveFloor (k x : ℤ) {d : ℤ} (hd : 0 < d) :
    (k*d+x)/d = k+x/d := by
  rw [add_comm,Int.add_mul_ediv_right _ _ hd.ne',add_comm]

theorem moveCeil (k x : ℤ) {d : ℤ} (hd : 0 < d) :
    roundUp (k*d+x) d = k+roundUp x d := by
  rw [ceil_eq hd,ceil_eq hd,add_assoc,moveFloor _ _ hd]

def floorK (k p n d : ℕ) : ℕ := ((k *ₙ d +ₙ p) -ₙ n) /ₙ d
def ceilK (k p n d : ℕ) : ℕ := up ((k *ₙ d +ₙ p) -ₙ n) d

theorem floorK_eq (k p n : ℕ) {d : ℕ} (hd : 0 < d) :
    (floorK k p n d : ℤ) = shift k ((↑p-↑n)/d) := by
  have hd' : 0 < (d:ℤ) := by omega
  rw [floorK,cast_div,cast_sub,div_floor0 _ hd'.le,Nat.add_eq,Nat.mul_eq,
    Int.natCast_add,Int.natCast_mul,add_sub_assoc,moveFloor _ _ hd']
  rfl

theorem ceilK_eq (k p n : ℕ) {d : ℕ} (hd : 0 < d) :
    (ceilK k p n d : ℤ) = shift k (roundUp (↑p-↑n) d) := by
  have hd' : 0 < (d:ℤ) := by omega
  rw [ceilK,up_val,cast_sub,up_floor0 _ hd'.le,Nat.add_eq,Nat.mul_eq,
    Int.natCast_add,Int.natCast_mul,add_sub_assoc,moveCeil _ _ hd']
  rfl

@[simp] theorem shift_min (k : ℕ) (x y : ℤ) :
    shift k (min x y) = min (shift k x) (shift k y) := by unfold shift; omega
@[simp] theorem shift_max (k : ℕ) (x y : ℤ) :
    shift k (max x y) = max (shift k x) (shift k y) := by unfold shift; omega
@[simp] theorem shift_nat (k x : ℕ) : shift k x = ↑(k +ₙ x) := by
  rw [shift,Nat.add_eq,Int.natCast_add,max_eq_right (by omega)]
@[simp] theorem shift_neg (k x : ℕ) : shift k (-↑x) = ↑(k -ₙ x) := by
  rw [shift,cast_sub,sub_eq_add_neg]
@[simp] theorem shift_zero (k : ℕ) : shift k 0 = k := by unfold shift; omega

structure Parts where
  p : ℕ
  n : ℕ

def Parts.val (q : Parts) : ℤ := ↑q.p-↑q.n

def terms (s : Bool) (e c x y N B d : ℕ) : Parts :=
  bif s then ⟨(c +ₙ e) *ₙ x *ₙ N +ₙ B *ₙ d,0⟩
  else ⟨(e -ₙ c) *ₙ x *ₙ N +ₙ B *ₙ d,(c -ₙ e) *ₙ y *ₙ N⟩

theorem terms_val (s : Bool) (e c x y N B d : ℕ) :
    (terms s e c x y N B d).val =
    let a : ℤ := (if s then (c:ℤ) else -↑c) + e
    a * (if 0 ≤ a then (x:ℤ) else ↑y) * N + B*d := by
  cases s with
  | true =>
    dsimp only
    simp [terms,Parts.val,show 0 ≤ (c:ℤ)+e by omega]
  | false =>
    simp only [terms,Parts.val,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.mul_eq,
      Nat.add_eq,Int.natCast_mul,Int.natCast_add,cast_sub]
    split
    · rw [max_eq_right (by omega : 0 ≤ (e:ℤ)-c),max_eq_left (by omega : (c:ℤ)-e ≤ 0)]
      ring
    rw [max_eq_left (by omega : (e:ℤ)-c ≤ 0),max_eq_right (by omega : 0 ≤ (c:ℤ)-e)]
    ring

