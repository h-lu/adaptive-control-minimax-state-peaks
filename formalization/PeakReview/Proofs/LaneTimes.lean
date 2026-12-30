module

public import PeakReview.Proofs.LaneAbs

/-! Checked signed products and multiplication by a fixed small natural. The wide factor can occur on either side. -/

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

variable {r s : ℕ → ℤ} {p q : ℕ → Bool}


def fitsProd (n x y k : ℕ) := holds n (64 -ₗ k) x && holds n k y

def product (n x y : ℕ) :=
  bif fitsProd n x y 27 then (times n x y 27,true)
  else bif fitsProd n y x 27 then (times n y x 27,true)
  else bif fitsProd n x y 20 then (times n x y 20,true)
  else bif fitsProd n y x 20 then (times n y x 20,true)
  else (times n x y 32,fitsProd n x y 32)

theorem Data.fitTime (hx : Data n x f) (hy : Data n y g) (hk : k ≤ 64)
    (ht : fitsProd n x y k) : Data n (times n x y k) (fun j => f j * g j) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  exact hx.prod hy hk (hx.short (by omega) ha) (hy.short hk hb)

theorem Data.product_val (hx : Data n x f) (hy : Data n y g)
    (ht : (product n x y).2) : Data n (product n x y).1 (fun j => f j*g j) := by
  simp only [product,Bool.cond_eq_ite] at ht ⊢
  split
  next h => exact hx.fitTime hy (by decide) h
  next h =>
    rw [ite_eq_right h] at ht
    split
    next hh => exact (hy.fitTime hx (by decide) hh).change (fun j _ => mul_comm ..)
    next hh =>
      rw [ite_eq_right hh] at ht
      split
      next hh' => exact hx.fitTime hy (by decide) hh'
      next hh' =>
        rw [ite_eq_right hh'] at ht
        split
        next hh'' => exact (hy.fitTime hx (by decide) hh'').change (fun j _ => mul_comm ..)
        next hh'' =>
          rw [ite_eq_right hh''] at ht
          exact hx.fitTime hy (by decide) ht

namespace Number

def mag (a : Number n) := magnitude n a.raw
def neg (a : Number n) := minus n a.raw

def mul (a b : Number n) : Number n where
  raw := signed n (Nat.xor (minus n a.raw) (minus n b.raw)) (product n (magnitude n a.raw) (magnitude n b.raw)).1
  ok := a.ok && b.ok && (product n (magnitude n a.raw) (magnitude n b.raw)).2 && holds n 62 (product n (magnitude n a.raw) (magnitude n b.raw)).1
  val := fun j => a.val j*b.val j
  valid := by
    intro h
    simp only [Bool.and_eq_true] at h
    have ha := a.valid h.1.1.1
    have hb := b.valid h.1.1.2
    have ht := ha.abs.product_val hb.abs h.1.2
    exact of_signed (ha.neg.xor hb.neg) ht (ht.short (by decide) h.2)
      fun j _ => sign_product _ _

def scale (k : ℕ) (a : Number n) : Number n where
  raw := signed n a.neg (a.mag *ₗ k)
  ok := a.ok && Nat.ble k 1048576 && holds n 44 a.mag && holds n 62 (a.mag *ₗ k)
  val := fun j => k * a.val j
  valid := by
    intro h
    simp only [Bool.and_eq_true,Nat.ble_eq] at h
    have ha := a.valid h.1.1.1
    have hw := ha.abs.short (by decide) h.1.2
    have ht := ha.abs.mul k (fun j hj => by
      have hh := Nat.mul_le_mul_left (a.val j).natAbs h.1.1.2
      have := hw j hj
      norm_num [B] at *;omega)
    apply of_signed ha.neg ht (ht.short (by decide) h.2)
    intro j hj
    conv => rhs;rw [← sign_val (a.val j)]
    cases negative (a.val j) <;> simp [bySign,mul_comm]

