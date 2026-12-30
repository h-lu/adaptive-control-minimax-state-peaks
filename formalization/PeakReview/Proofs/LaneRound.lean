module

public import PeakReview.Proofs.LaneSigns

/-! Signed division and ceilings, with a direct shift when the divisor is a power of two. -/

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


def absQuot (n x y : ℕ) :=
  divide n (numWord n x y) (denWord n y) +ₗ gate (minus n x) (nonzero n (magnitude n y))

theorem Code.quotient (hx : Code n x r) (hy : Code n y s) (hh : holds n 31 (magnitude n y)) :
    Data n (absQuot n x y) (fun j => unsignedQuot (r j) (s j)) := by
  have hm : ∀ j, j < n → unsignedNum (r j) (s j) < T := by
    intro j hj;unfold unsignedNum
    cases nz (s j)
    · exact show 0 < T by decide
    exact (Nat.sub_le ..).trans_lt (hx.abs_lt j hj)
  obtain ⟨hd,hp⟩ := hy.den hh
  have hv := (hx.num hy).longQuot hd hm hp
  apply hv.add (hy.nzflag.gate hx.neg)
  intro j hj
  have hl := (Nat.div_le_self (unsignedNum (r j) (s j)) (unsignedDen (s j))).trans_lt (hm j hj)
  have ht : 1 < T := by decide
  rw [bt]
  dsimp only
  cases nz (s j) <;> cases negative (r j) <;>
    simp only [Bool.cond_true,Bool.cond_false,Bool.toNat_true,Bool.toNat_false] <;>omega

namespace Number

def div (a b : Number n) : Number n where
  raw := signed n (Nat.xor a.neg b.neg) (absQuot n a.raw b.raw)
  ok := a.ok && b.ok && holds n 31 b.mag && holds n 62 (absQuot n a.raw b.raw)
  val := fun j => a.val j/b.val j
  valid := by
    intro h
    simp only [Bool.and_eq_true] at h
    have ha := a.valid h.1.1.1
    have hb := b.valid h.1.1.2
    have hu := ha.quotient hb h.1.2
    exact of_signed (ha.neg.xor hb.neg) hu (hu.short (by decide) h.2)
      fun j _ => sign_quot _ _

def ceil (a b : Number n) := (a.flip.div b).flip

def adjust (k : ℕ) := U -ₗ Nat.shiftRight U k

theorem shift_val (hk : k ≤ 62) (ha : a < T) :
    a / 2^k + adjust k < T ∧
    (↑(a / 2^k + adjust k):ℤ) - U = ((a : ℤ)-U) / (2:ℤ)^k := by
  have hd : 2^k ∣ U := by rw [bias];exact pow_dvd_pow _ hk
  have hs : adjust k = U-U/2^k := by
    change U - (U >>> k) = _
    rw [Nat.shiftRight_eq_div_pow]
  rw [hs]
  have hp : U / 2^k ≤ U := Nat.div_le_self ..
  have hh := Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k) (x := a) (y := 2*(U/2^k))
  rw [mul_assoc,Nat.div_mul_cancel hd,← tu] at hh
  have := hh.mpr ha
  constructor
  · rw [tu];omega
  rw [Nat.cast_add,Nat.cast_sub hp,show (2:ℤ)^k = ↑((2:ℕ)^k) by norm_cast]
  have hn : (U:ℤ) = ↑(U / 2^k) * (↑(2^k:ℕ) : ℤ) := by exact_mod_cast (Nat.div_mul_cancel hd).symm
  conv => rhs;lhs;rhs;rw [hn]
  rw [sub_eq_add_neg (a:ℤ),← neg_mul,Int.add_mul_ediv_right _ _ (by positivity),Int.natCast_ediv]
  ring

def shift (a : Number n) (k : ℕ) : Number n where
  raw := shr n a.raw k +ₗ repeatWord n (adjust k)
  ok := a.ok && Nat.ble k 62
  val := fun j => a.val j / (2:ℤ)^k
  valid := by
    intro h
    obtain ⟨ha,hk⟩ := Bool.and_eq_true_iff.mp h
    have hx := a.valid ha
    have hk' := Nat.ble_eq.mp hk
    have hu := fun j hj => shift_val hk' (hx.width j hj)
    have hr : adjust k < B := (Nat.sub_le ..).trans_lt (by decide : U < B)
    have hw := (hx.fields.shr (show k ≤ 64 by omega)).add (repeated n hr) fun j hj =>
      (hu j hj).1.trans (by decide)
    exact hw.code (fun j hj => (hu j hj).1) (fun j hj => by rw [← hx.val _ hj];exact (hu j hj).2)

def upShift (a : Number n) (k : ℕ) := (a.flip.shift k).flip

