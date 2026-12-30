module

public import PeakReview.Proofs.LaneProd

/-! Boolean fields and comparisons. The leading bit records the outcome of a nonnegative subtraction with one extra bit. -/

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


def negBit (n x : ℕ) := Nat.xor x (unitWord n)
def mux (e x y : ℕ) := Nat.xor y (gate (Nat.xor x y) e)
def geq (n x y : ℕ) := bit n ((x +ₗ repeatWord n T) -ₗ y) 63

def Flag (n x : ℕ) (p : ℕ → Bool) := Data n x (fun j => (p j).toNat)
variable {p q : ℕ → Bool}

private theorem fbound (s : Bool) : s.toNat ≤ 1 := by cases s <;> decide

theorem setBit (n : ℕ) : Flag n (unitWord n) (fun _ => true) := ones n
theorem clearBit (n : ℕ) : Flag n 0 (fun _ => false) := zero n

theorem Flag.on (hx : Flag n x p) (he : x = unitWord n) (hj : j < n) : p j = true := by
  have ht := (show Data n x _ from hx).digit hj
  rw [he,(ones n).digit hj] at ht
  cases heq : p j
  · rw [heq] at ht;contradiction
  rfl

theorem Flag.off (hx : Flag n x p) (he : x = 0) (hj : j < n) : p j = false := by
  have ht := (show Data n x _ from hx).digit hj
  rw [he,(zero n).digit hj] at ht
  cases heq : p j
  · rfl
  rw [heq] at ht;contradiction

theorem Flag.not (hx : Flag n x p) : Flag n (negBit n x) (fun j => !(p j)) := by
  unfold Flag at *
  apply (hx.xor (ones n)).change
  intro i hi;dsimp only;cases p i <;> decide

theorem Flag.and (hx : Flag n x p) (hy : Flag n y q) : Flag n (Nat.land x y) (fun j => p j && q j) := by
  unfold Flag at *
  apply (hx.land hy).change
  intro i hi;dsimp only;cases p i <;> cases q i <;> decide

theorem Flag.or (hx : Flag n x p) (hy : Flag n y q) : Flag n (Nat.lor x y) (fun j => p j || q j) := by
  unfold Flag at *
  apply (hx.lor hy).change
  intro i hi;dsimp only;cases p i <;> cases q i <;> decide

theorem Flag.xor (hx : Flag n x p) (hy : Flag n y q) : Flag n (Nat.xor x y) (fun j => p j ^^ q j) := by
  unfold Flag at *
  apply (hx.xor hy).change
  intro i hi;dsimp only;cases p i <;> cases q i <;> decide

theorem Flag.gate (he : Flag n a p) (hx : Data n x f) :
    Data n (gate x a) (fun j => bif p j then f j else 0) := by
  apply (hx.gate_val he (fun _ _ => fbound _)).change
  intro i hi;cases p i <;> simp

theorem Flag.switch (he : Flag n a p) (hx : Data n x f) (hy : Data n y g) :
    Data n (mux a x y) (fun j => bif p j then f j else g j) := by
  apply (hy.xor (he.gate (hx.xor hy))).change
  intro i hi
  cases p i
  · simp
  simp only [Bool.cond_true,Nat.xor_comm (f i),← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem geq_digit (ha : a < T) (hb : b < T) :
    (a + T - b)/2^63%2 = (decide (b ≤ a)).toNat := by
  rw [←top]
  by_cases hh : b ≤ a
  · rw [decide_eq_true hh,Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    rfl
  rw [decide_eq_false hh,Nat.div_eq_of_lt (by omega)]
  rfl

theorem Data.geq_val (hx : Data n x f) (hy : Data n y g)
    (hf : ∀ j, j < n → f j < T) (hg : ∀ j, j < n → g j < T) :
    Flag n (geq n x y) (fun j => decide (g j ≤ f j)) := by
  have ht := hx.add (repeated n (by decide : T < B)) fun i hi => by
    rw [bt];have := hf i hi;omega
  have hu := ht.sub hy fun i hi => (hg i hi).le.trans (Nat.le_add_left ..)
  exact (hu.bitAt (by decide : 63 < 64)).change fun i hi => geq_digit (hf i hi) (hg i hi)

