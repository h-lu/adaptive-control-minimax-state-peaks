module

public import PeakReview.Proofs.LaneWord

/-! No carries or borrows between fields under the stated local bounds. -/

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


theorem put_add (n : ℕ) (f g : ℕ → ℕ) :
    put n f + put n g = put n (fun j => f j + g j) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [put,put,put,← ih (fun j => f (j+1)) (fun j => g (j+1))]
    ring

theorem put_mul (n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    put n f * a = put n (fun j => f j * a) := by
  induction n generalizing f with
  | zero => simp [put]
  | succ n ih =>
    rw [put,put,← ih (fun j => f (j+1))]
    ring

theorem Data.add (hx : Data n x f) (hy : Data n y g)
    (h : ∀ j, j < n → f j + g j < B) :
    Data n (x +ₗ y) (fun j => f j + g j) :=
  ⟨h,by rw [Nat.add_eq,hx.eq,hy.eq,put_add]⟩

theorem Data.mul (hx : Data n x f) (a : ℕ)
    (h : ∀ j, j < n → f j * a < B) :
    Data n (x *ₗ a) (fun j => f j * a) :=
  ⟨h,by rw [Nat.mul_eq,hx.eq,put_mul]⟩

theorem Data.shl (hx : Data n x f) (a : ℕ) (h : ∀ j, j < n → f j * 2^a < B) :
    Data n (Nat.shiftLeft x a) (fun j => f j * 2^a) := by
  change Data n (x <<< a) _
  rw [Nat.shiftLeft_eq];exact hx.mul _ h

theorem Data.sub (hx : Data n x f) (hy : Data n y g)
    (h : ∀ j, j < n → g j ≤ f j) :
    Data n (x -ₗ y) (fun j => f j - g j) := by
  let t := fun j => f j - g j
  have ht : Data n (put n t) t :=
    ⟨fun j hj => lt_of_le_of_lt (Nat.sub_le ..) (hx.fits _ hj),rfl⟩
  have ha := ht.add hy (by
    intro j hj
    rw [show t j + g j = f j from Nat.sub_add_cancel (h _ hj)]
    exact hx.fits _ hj)
  have he := (ha.change (g := f) fun j hj => Nat.sub_add_cancel (h j hj)).uni hx
  rw [Nat.add_eq] at he
  rw [Nat.sub_eq,← he,Nat.add_sub_cancel]
  exact ht

def unitWord (n : ℕ) := (Nat.shiftLeft 1 (64 *ₗ n) -ₗ 1) /ₗ M
def repeatWord (n a : ℕ) := unitWord n *ₗ a

theorem bits (n : ℕ) : B^n = 2^(64*n) := by rw [base,pow_mul]

theorem ones (n : ℕ) : Data n (unitWord n) (fun _ => 1) := by
  have hp : put n (fun _ => 1)*M + 1 = B^n := by
    induction n with
    | zero => simp [put]
    | succ n ih =>
      rw [put,pow_succ',← ih]
      generalize put n (fun _ => 1) = k
      rw [bm];ring
  refine ⟨fun _ _ => by decide,?_⟩
  change (1 <<< (64*n) - 1)/M = _
  rw [Nat.shiftLeft_eq,one_mul,← bits,← hp,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide)]

theorem repeated (n : ℕ) (ha : a < B) :
    Data n (repeatWord n a) (fun _ => a) :=
  ((ones n).mul a (by intro i hi;simpa using ha)).change (by intros; simp)

theorem read_and (x y j : ℕ) : read (x &&& y) j = read x j &&& read y j := by
  unfold read; rw [bits,Nat.and_div_two_pow,base,Nat.and_mod_two_pow]

theorem read_or (x y j : ℕ) : read (x ||| y) j = read x j ||| read y j := by
  unfold read; rw [bits,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_or_distrib,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,base,Nat.or_mod_two_pow]

theorem read_xor (x y j : ℕ) : read (x ^^^ y) j = read x j ^^^ read y j := by
  unfold read; rw [bits,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,base,Nat.xor_mod_two_pow]

theorem Data.land (hx : Data n x f) (hy : Data n y g) :
    Data n (Nat.land x y) (fun j => f j &&& g j) :=
  of_read (Nat.and_le_left.trans_lt hx.lt) (fun j hj => by
    change read (x &&& y) j = _
    rw [read_and,hx.digit hj,hy.digit hj])

theorem Data.lor (hx : Data n x f) (hy : Data n y g) :
    Data n (Nat.lor x y) (fun j => f j ||| g j) := by
  have h := Nat.or_lt_two_pow (hx.lt.trans_eq (bits n)) (hy.lt.trans_eq (bits n))
  exact of_read (h.trans_eq (bits n).symm) (fun j hj => by
    change read (x ||| y) j = _
    rw [read_or,hx.digit hj,hy.digit hj])

theorem Data.xor (hx : Data n x f) (hy : Data n y g) :
    Data n (Nat.xor x y) (fun j => f j ^^^ g j) := by
  have h := Nat.xor_lt_two_pow (hx.lt.trans_eq (bits n)) (hy.lt.trans_eq (bits n))
  exact of_read (h.trans_eq (bits n).symm) (fun j hj => by
    change read (x ^^^ y) j = _
    rw [read_xor,hx.digit hj,hy.digit hj])

