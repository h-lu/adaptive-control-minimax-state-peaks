module

public import PeakReview.Proofs.LaneMask

/-! Multiplication by masking shifted summands. Each sum fits in its own field throughout the calculation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp

variable {x y z a b k j : ℕ} {f g h : ℕ → ℕ}


def gate (x e : ℕ) := Nat.land x (e *ₗ M)
def times (n x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => times n x y k +ₗ gate (Nat.shiftLeft x k) (bit n y k)

theorem Data.gate_val (hx : Data n x f) (hy : Data n y g)
    (hg : ∀ j, j < n → g j ≤ 1) :
    Data n (gate x y) (fun j => f j * g j) := by
  apply (hx.land (hy.mul M (by
    intro j hj
    exact (mul_le_of_le_one_left (Nat.zero_le _) (hg j hj)).trans_lt (by decide)))).change
  intro j hj
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hg j hj) with he|he
  · simp [he]
  rw [he,mul_one,one_mul,full (hx.fits _ hj)]

theorem prod_lt (ha : a < 2^(64-k)) (hb : b < 2^k) (hk : k ≤ 64) :
    a*b < B := by
  have h := Nat.mul_lt_mul_of_lt_of_lt ha hb
  rwa [← pow_add,Nat.sub_add_cancel hk,← base] at h

theorem Data.lowProd (hx : Data n x f) (hy : Data n y g) (hk : k ≤ 64)
    (hf : ∀ j, j < n → f j < 2^(64-k)) :
    Data n (times n x y k) (fun j => f j * (g j % 2^k)) := by
  induction k with
  | zero => exact (zero n).change (by intro j hj;simp only [pow_zero,Nat.mod_one,mul_zero])
  | succ k ih =>
    have hv := ih (by omega) fun j hj => (hf j hj).trans_le
      (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (by omega))
    have hs := hx.shl k (fun j hj =>
      prod_lt (hf j hj) (Nat.pow_lt_pow_right (by decide) (by omega)) hk)
    have hu := hs.gate_val (hy.bitAt (show k < 64 by omega)) fun j hj =>
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
    have he : ∀ j, f j * (g j % 2^k)+f j*2^k*(g j/2^k%2) = f j*(g j % 2^(k+1)) :=
      fun _ => by rw [Nat.mod_pow_succ,mul_add,mul_assoc]
    exact (hv.add hu fun j hj => (he j).trans_lt
      (prod_lt (hf j hj) (Nat.mod_lt _ (Nat.two_pow_pos _)) hk)).change (fun j _ => he j)

theorem Data.prod (hx : Data n x f) (hy : Data n y g) (hk : k ≤ 64)
    (hf : ∀ j, j < n → f j < 2^(64-k)) (hg : ∀ j, j < n → g j < 2^k) :
    Data n (times n x y k) (fun j => f j*g j) :=
  (hx.lowProd hy hk hf).change (fun j hj => by rw [Nat.mod_eq_of_lt (hg j hj)])

