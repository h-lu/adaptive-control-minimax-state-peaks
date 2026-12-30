module

public import PeakReview.Proofs.QuickBlock

/-! Unsigned projection magnitudes and the two orientations of the determinant before tightening. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def Band.mul (x y : Band) : Band := ⟨x.l *ₙ y.l,x.h *ₙ y.h⟩

def spread (x y : Band) (s : Bool) : Band :=
  bif s then ⟨big (x.l -ₙ y.h) (y.l -ₙ x.h),big (x.h -ₙ y.l) (y.h -ₙ x.l)⟩
  else ⟨x.l +ₙ y.l,x.h +ₙ y.h⟩

def proj (N : ℕ) (a b : Band) (p : Duo) (s : Bool) (r : ℕ) : Band :=
  let e := spread (a.mul p.x) (b.mul p.y) s
  ⟨e.l /ₙ N,small r (up e.h N)⟩

def det0 (p t : Duo) (s u : Bool) : Band :=
  spread (p.x.mul t.y) (p.y.mul t.x) (s == u)

variable {x y a b : Band} {p t : Duo} {N r : ℕ}

@[simp] theorem good_iff (x : Band) : x.good ↔ x.l ≤ x.h := by simp [Band.good]

theorem mul_good (hx : x.good) (hy : y.good) : (x.mul y).good :=
  (good_iff _).mpr (Nat.mul_le_mul ((good_iff _).mp hx) ((good_iff _).mp hy))

theorem spread_val (hx : x.good) (hy : y.good) (s u : Bool) :
    absI (minusI (signedI u x.val) (signedI s y.val)) = (spread x y (s == u)).val := by
  rw [good_iff] at hx hy
  cases s <;> cases u <;>
    simp [signedI,spread,absI,minusI,negI,Band.val] <;> omega

theorem proj_val (ha : a.good) (hb : b.good) (hp : p.good) (s : Bool) :
    projectionI N a.val b.val (p.val s) r = (proj N a b p s r).val := by
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hp
  have he := spread_val (mul_good ha hx) (mul_good hb hy) s true
  rw [show (s == true) = s by cases s <;> rfl] at he
  change absI (minusI (a.mul p.x).val (signedI s (b.mul p.y).val)) = _ at he
  have hm (x y : Band) :
      (ZI.mk (x.val.lo*y.val.lo) (x.val.hi*y.val.hi)) = (x.mul y).val := by
    simp [Band.val,Band.mul]
  dsimp only [projectionI,Duo.val,proj]
  rw [hm,hm,he]
  simp only [Band.val,cast_div,small_nat,Nat.cast_min,up_val]

theorem det0_val (hp : p.good) (ht : t.good) (s u : Bool) :
    absI (crossI 1 (p.val s) (t.val u)) = (det0 p t s u).val := by
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨hz,hw⟩ := Bool.and_eq_true_iff.mp ht
  rw [det0,← spread_val (mul_good hx hw) (mul_good hy hz)]
  simp [crossI,Duo.val,Band.val,Band.mul,roundUp]

