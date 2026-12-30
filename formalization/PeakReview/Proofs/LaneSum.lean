module

public import PeakReview.Proofs.LaneSigned

/-! Checked biased addition and subtraction. Both high bits are tested before subtracting the bias. -/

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


def centerOK (n x : ℕ) :=
  Nat.beq (Nat.xor (bit n x 62) (bit n x 63)) (unitWord n)

theorem safeCenter (ha : a < B) (he : (a/2^62%2 ^^^ a/2^63%2) = 1) :
    U ≤ a ∧ a < 3*U := by
  norm_num [B] at ha
  change a/4611686018427387904%2 ^^^ a/9223372036854775808%2 = 1 at he
  unfold U
  by_contra hn
  have e : a/4611686018427387904%2 = a/9223372036854775808%2 := by omega
  rw [e,Nat.xor_self] at he;contradiction

theorem Data.center (hx : Data n x f) (he : centerOK n x)
    (hv : ∀ j, j < n → ↑(f j) - 2*(U : ℤ) = r j) :
    Code n (x -ₗ repeatWord n U) r := by
  have hg := (hx.bitAt (by decide : 62 < 64)).xor (hx.bitAt (by decide : 63 < 64))
  have h : ∀ j, j < n → U ≤ f j ∧ f j < 3*U := by
    intro i hi
    have hh := hg.digit hi
    rw [show Nat.xor (bit n x 62) (bit n x 63) = unitWord n from Nat.beq_eq.mp he,
      (ones n).digit hi] at hh
    exact safeCenter (hx.fits i hi) hh.symm
  apply (hx.sub (repeated n (by decide : U < B)) fun i hi => (h i hi).1).code
  · intro i hi
    have := h i hi;rw [tu];omega
  intro i hi
  have := hv i hi
  have := h i hi
  omega

namespace Number

def sum (a b : Number n) : Number n where
  raw := (a.raw +ₗ b.raw) -ₗ repeatWord n U
  ok := a.ok && b.ok && centerOK n (a.raw +ₗ b.raw)
  val := fun j => a.val j + b.val j
  valid := by
    intro h
    simp only [Bool.and_eq_true] at h
    have ha := a.valid h.1.1
    have hb := b.valid h.1.2
    apply (ha.fields.add hb.fields _).center h.2
    · intro j hj
      rw [← ha.val j hj,← hb.val j hj];omega
    intro j hj;rw [bt]
    have := ha.width j hj
    have := hb.width j hj;omega

def subRaw (n a b : ℕ) := (a +ₗ repeatWord n T) -ₗ b

def diff (a b : Number n) : Number n where
  raw := subRaw n a.raw b.raw -ₗ repeatWord n U
  ok := a.ok && b.ok && centerOK n (subRaw n a.raw b.raw)
  val := fun j => a.val j - b.val j
  valid := by
    intro h
    simp only [Bool.and_eq_true] at h
    have ha := a.valid h.1.1
    have hb := b.valid h.1.2
    have hs := ha.fields.add (repeated n (by decide : T < B)) fun j hj => by
      have := ha.width j hj;rw [bt];omega
    apply (hs.sub hb.fields (fun j hj => (hb.width j hj).le.trans (Nat.le_add_left ..))).center h.2
    intro j hj
    rw [← ha.val j hj,← hb.val j hj]
    have := hb.width j hj;have := tu;omega

def flip (a : Number n) : Number n where
  raw := repeatWord n T -ₗ a.raw
  ok := a.ok && holds n 63 (repeatWord n T -ₗ a.raw)
  val := fun j => -a.val j
  valid := by
    intro h
    obtain ⟨ht,hh⟩ := Bool.and_eq_true_iff.mp h
    have ha := a.valid ht
    have hs := (repeated n (by decide : T < B)).sub ha.fields fun j hj => (ha.width j hj).le
    apply hs.code (hs.short (by decide) hh)
    intro j hj
    rw [← ha.val j hj]
    have := ha.width j hj;have := tu;omega

