module

public import PeakReview.Proofs.LaneOps

/-! Fieldwise powers of two, low-bit extraction and range checks. -/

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


def lowMask (n k : ℕ) := repeatWord n (Nat.shiftLeft 1 k -ₗ 1)
def part (n x a b : ℕ) := Nat.land (Nat.shiftRight x a) (lowMask n b)
def shr (n x a : ℕ) := part n x a (64 -ₗ a)
def bit (n x a : ℕ) := Nat.land (Nat.shiftRight x a) (unitWord n)
def holds (n k x : ℕ) := Nat.beq (Nat.land x (lowMask n k)) x

theorem bound (hk : k ≤ 64) : 2^k-1 < B := by
  have := Nat.pow_le_pow_right (show (0:ℕ) < 2 by decide) hk
  rw [base];omega

theorem mask (n : ℕ) (hk : k ≤ 64) : Data n (lowMask n k) (fun _ => 2^k-1) := by
  change Data n (repeatWord n ((1 <<< k)-1)) _
  rw [Nat.shiftLeft_eq,one_mul]
  exact repeated n (bound hk)

theorem Data.part (hx : Data n x f) (ha : a+b ≤ 64) :
    Data n (part n x a b) (fun j => f j / 2^a % 2^b) := by
  have hm := mask n (show b ≤ 64 by omega)
  apply of_read (Nat.and_le_right.trans_lt hm.lt)
  intro j hj
  change read (x >>> a &&& lowMask n b) j = _
  have hb : 2^b ∣ B := by rw [base];apply pow_dvd_pow;omega
  have hc : 2^b*2^a ∣ B := by rw [←pow_add,base];apply pow_dvd_pow;omega
  rw [read_and,hm.digit hj,Nat.and_two_pow_sub_one_eq_mod,← hx.digit hj]
  unfold read
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,mul_comm (2^a),← Nat.div_div_eq_div_mul,
    Nat.mod_mod_of_dvd _ hb,← Nat.mod_mul_left_div_self,← Nat.mod_mul_left_div_self (_ % B),
    Nat.mod_mod_of_dvd _ hc]

theorem Data.shr (hx : Data n x f) (ha : a ≤ 64) :
    Data n (shr n x a) (fun j => f j / 2^a) := by
  apply (hx.part (show a+(64-a) ≤ 64 by omega)).change
  intro j hj
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←pow_add,Nat.sub_add_cancel ha,←base]
  exact hx.fits j hj

theorem Data.bitAt (hx : Data n x f) (ha : a < 64) :
    Data n (bit n x a) (fun j => f j / 2^a % 2) := by
  have he : lowMask n 1 = unitWord n := by
    change unitWord n * 1 = _
    rw [mul_one]
  unfold bit
  rw [←he]
  exact hx.part (show a+1 ≤ 64 by omega)

theorem Data.short (hx : Data n x f) (hk : k ≤ 64) (h : holds n k x) :
    ∀ j, j < n → f j < 2^k := by
  intro j hj
  have hh := (hx.land (mask n hk)).digit hj
  have he : Nat.land x (lowMask n k) = x := Nat.beq_eq.mp h
  rw [he,hx.digit hj,Nat.and_two_pow_sub_one_eq_mod] at hh
  exact hh.trans_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem Data.check (hx : Data n x f) (hk : k ≤ 64) (h : ∀ j, j < n → f j < 2^k) :
    holds n k x := by
  apply Nat.beq_eq.mpr
  exact ((hx.land (mask n hk)).change (g := f) (fun j hj => by
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (h j hj)])).uni hx

theorem full (ha : a < B) : a &&& M = a := by
  rw [show M = 2^64-1 by decide,Nat.and_two_pow_sub_one_eq_mod,←base,Nat.mod_eq_of_lt ha]

