module

public import PeakReview.Proofs.LaneSum

/-! Conversion between signed and absolute fields, with the sign stored in one bit per field. -/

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


def minus (n x : ℕ) := negBit n (bit n x 62)
def magnitude (n x : ℕ) :=
  mux (minus n x) (repeatWord n T -ₗ x) x -ₗ repeatWord n U

def signed (n e x : ℕ) :=
  mux e (repeatWord n U -ₗ x) (repeatWord n U +ₗ x)

def negative (a : ℤ) := decide (a < 0)
def bySign (p : Bool) (a : ℕ) : ℤ := bif p then -(a:ℤ) else a

theorem sign_val (a : ℤ) : bySign (negative a) a.natAbs = a := by
  by_cases h : a < 0
  · simp [bySign,negative,h,abs_of_neg h]
  simp [bySign,negative,h,abs_of_nonneg (le_of_not_gt h)]

theorem Code.neg (hx : Code n x r) : Flag n (minus n x) (fun j => negative (r j)) := by
  have hd : Flag n (bit n x 62) (fun j => !(negative (r j))) := by
    apply (hx.fields.bitAt (by decide : 62 < 64)).change
    intro j hj
    have hv := hx.val _ hj
    have hw := hx.width _ hj;rw [tu] at hw
    unfold negative
    by_cases hh : r j < 0
    · simp only [decide_eq_true hh,Bool.not_true,Bool.toNat_false]
      rw [←bias,Nat.div_eq_of_lt (by omega)]
    simp only [decide_eq_false hh,Bool.not_false,Bool.toNat_true]
    rw [←bias,Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
  simpa only [Bool.not_not,minus] using hd.not

theorem Code.abs (hx : Code n x r) :
    Data n (magnitude n x) (fun j => (r j).natAbs) := by
  have hh := (repeated n (by decide : T < B)).sub hx.fields fun i hi => (hx.width i hi).le
  have hv := hx.neg.switch hh hx.fields
  have hu : ∀ j, j < n → U ≤ (bif negative (r j) then T - read x j else read x j) := by
    intro j hj
    have := hx.val j hj;have := tu
    unfold negative
    by_cases h : r j < 0
    · rw [decide_eq_true h,Bool.cond_true];omega
    rw [decide_eq_false h,Bool.cond_false];omega
  apply (hv.sub (repeated n (by decide : U < B)) hu).change
  intro j hj
  have := hx.val j hj;have := tu
  unfold negative
  by_cases h : r j < 0
  · rw [decide_eq_true h,Bool.cond_true];omega
  rw [decide_eq_false h,Bool.cond_false];omega

theorem of_signed (he : Flag n a p) (hx : Data n x f)
    (hw : ∀ j, j < n → f j < U)
    (hr : ∀ j, j < n → bySign (p j) (f j) = r j) :
    Code n (signed n a x) r := by
  have h := repeated n (by decide : U < B)
  have hl := h.sub hx fun i hi => (hw i hi).le
  have hu := h.add hx fun i hi => by
    have := hw i hi;rw [bt,tu];omega
  apply (he.switch hl hu).code
  · intro i hi
    have := hw i hi;rw [tu];cases p i <;> simp only [Bool.cond_true,Bool.cond_false] <;> omega
  intro i hi
  rw [← hr i hi]
  have := hw i hi
  cases p i <;> simp only [bySign,Bool.cond_true,Bool.cond_false] <;> omega

theorem sign_product (a b : ℤ) :
    bySign (negative a ^^ negative b) (a.natAbs * b.natAbs) = a*b := by
  conv => rhs;rw [←sign_val a,←sign_val b]
  cases negative a <;> cases negative b <;> simp [bySign]

