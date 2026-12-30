module

public import PeakReview.Proofs.LaneFlag

/-! Moving whole fields and selecting them. No sorting property of the proposed masks is needed for soundness. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes


open scoped LaneOp
variable {x y z a b k j : ℕ} {f g : ℕ → ℕ}

def truncate (n x : ℕ) := Nat.land x (Nat.shiftLeft 1 (64 *ₗ n) -ₗ 1)
def advanceBy (x k : ℕ) := Nat.shiftLeft x (64 *ₗ k)
def tailBy (x k : ℕ) := Nat.shiftRight x (64 *ₗ k)

theorem trunc_eq (n x : ℕ) : truncate n x = x % B^n := by
  change x &&& (1 <<< (64*n)-1) = _
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,bits]

theorem trunc_read (hj : j < n) (x : ℕ) : read (truncate n x) j = read x j := by
  rw [trunc_eq,read,read,← Nat.mod_mul_left_div_self,← Nat.mod_mul_left_div_self x,
    ← pow_succ',Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hj)]

theorem truncated (n x : ℕ) : Data n (truncate n x) (read x) :=
  of_read (by rw [trunc_eq];exact Nat.mod_lt _ (pow_pos pb _)) fun _ hj => trunc_read hj x

theorem above (hx : x < B^n) (hj : n ≤ j) : read x j = 0 := by
  have := hx.trans_le (Nat.pow_le_pow_right pb hj)
  rw [read,Nat.div_eq_of_lt this,Nat.zero_mod]

theorem stride_read (x k j : ℕ) :
    read (advanceBy x k) j = if k ≤ j then read x (j-k) else 0 := by
  change read (x <<< (64*k)) j = _
  rw [Nat.shiftLeft_eq,←bits,read]
  split
  next h =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,mul_comm x,←Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (pow_pos pb _),Nat.add_sub_cancel_left];rfl
  next h =>
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k by omega)
    rw [hl,pow_add,pow_succ,mul_comm x,mul_assoc,mul_assoc,
      Nat.mul_div_cancel_left _ (pow_pos pb _),Nat.mul_mod_right]

theorem tail_read (x k j : ℕ) : read (tailBy x k) j = read x (k+j) := by
  change read (x >>> (64*k)) j = _
  rw [Nat.shiftRight_eq_div_pow,←bits,read,read,pow_add,Nat.div_div_eq_div_mul]

def twoWords (n x y : ℕ) := Nat.lor (truncate n x) (advanceBy y n)

theorem two_read (n x y j : ℕ) :
    read (twoWords n x y) j = if j < n then read x j else read y (j-n) := by
  change read (truncate n x ||| advanceBy y n) j = _
  rw [read_or,stride_read]
  by_cases h : j < n
  · rw [ite_eq_left h,ite_eq_right h.not_ge,trunc_read h,Nat.or_zero]
  have he := above (truncated n x).lt (le_of_not_gt h)
  rw [ite_eq_right h,he,Nat.zero_or,ite_eq_left (le_of_not_gt h)]

def selectFlag (n x : ℕ) := Nat.land (unitWord n) x

theorem masked (n x : ℕ) : Data n (selectFlag n x) (fun i => 1 &&& read x i) := by
  apply of_read (Nat.and_le_left.trans_lt (ones n).lt)
  intro j hj
  rw [read_and,(ones n).digit hj]

theorem select_read (n x y z : ℕ) (hj : j < n) :
    read (mux (selectFlag n z) x y) j =
      if 1 &&& read z j = 0 then read y j else read x j := by
  have he : 1 &&& read z j ≤ 1 := Nat.and_le_left
  have hM := (masked n z).mul M fun i _ =>
    (mul_le_of_le_one_left (Nat.zero_le M) Nat.and_le_left).trans_lt (by decide : M < B)
  change read (y ^^^ ((x ^^^ y) &&& (selectFlag n z *ₗ M))) j = _
  rw [read_xor,read_and,read_xor,hM.digit hj]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with hh|hh
  · rw [hh,zero_mul,Nat.and_zero,Nat.xor_zero,ite_eq_left rfl]
  have hx : read x j ^^^ read y j < B := by
    rw [←read_xor];exact Nat.mod_lt _ pb
  rw [hh,one_mul,full hx,Nat.xor_comm (read x j),←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  simp

