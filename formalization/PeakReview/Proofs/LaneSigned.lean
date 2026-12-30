module

public import PeakReview.Proofs.LaneDivision

/-! Signed integers with a bias of 2^62. A word can certify a result only when the arithmetic checks attached to it pass. -/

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


structure Code (n x : ℕ) (r : ℕ → ℤ) : Prop where
  fields : Data n x (read x)
  width : ∀ j, j < n → read x j < T
  val : ∀ j, j < n → ↑(read x j) - (U : ℤ) = r j

structure Number (n : ℕ) where
  raw : ℕ
  ok : Bool
  val : ℕ → ℤ
  valid : ok → Code n raw val

structure Test (n : ℕ) where
  raw : ℕ
  ok : Bool
  val : ℕ → Bool
  valid : ok → Flag n raw val

theorem Data.code (hx : Data n x f) (hh : ∀ j, j < n → f j < T)
    (hv : ∀ j, j < n → ↑(f j) - (U : ℤ) = r j) : Code n x r :=
  ⟨raw hx.lt,fun j hj => by rw [hx.digit hj]; exact hh _ hj,
    fun j hj => by rw [hx.digit hj]; exact hv _ hj⟩

theorem Code.range (hx : Code n x r) (hj : j < n) : -(U:ℤ) ≤ r j ∧ r j < (U:ℤ) := by
  have := hx.width j hj
  rw [tu] at this
  rw [← hx.val j hj]
  omega

def Number.field (n x : ℕ) : Number n where
  raw := x
  ok := Nat.blt x (Nat.shiftLeft 1 (64 *ₗ n)) && holds n 63 x
  val := fun j => ↑(read x j) - (U : ℤ)
  valid := by
    intro ht
    obtain ⟨he,hb⟩ := Bool.and_eq_true_iff.mp ht
    have hx : x < 1 <<< (64*n) := Nat.blt_eq.mp he
    rw [Nat.shiftLeft_eq,one_mul,← bits] at hx
    have hd := Lanes.raw hx
    exact ⟨hd,hd.short (by decide) hb,fun _ _ => rfl⟩

def Number.fixed (n a : ℕ) : Number n where
  raw := repeatWord n (a +ₗ U)
  ok := Nat.blt a U
  val := fun _ => a
  valid := by
    intro ht
    have he := Nat.blt_eq.mp ht
    have h : a+U < T := by rw [tu];omega
    exact (repeated n (h.trans (by decide))).code (fun _ _ => h) (by intros;omega)

instance (m : ℕ) : OfNat (Number n) m := ⟨Number.fixed n m⟩

def Test.fixed (n : ℕ) (q : Bool) : Test n where
  raw := bif q then unitWord n else 0
  ok := true
  val := fun _ => q
  valid := by
    intro _
    cases q
    · exact clearBit n
    exact setBit n

namespace Test
variable (a b : Test n)

def flip : Test n where
  raw := negBit n a.raw
  ok := a.ok
  val := fun j => !(a.val j)
  valid := fun h => (a.valid h).not

def both : Test n where
  raw := Nat.land a.raw b.raw
  ok := a.ok && b.ok
  val := fun j => a.val j && b.val j
  valid := fun h => (a.valid (Bool.and_eq_true_iff.mp h).1).and (b.valid (Bool.and_eq_true_iff.mp h).2)

def either : Test n where
  raw := Nat.lor a.raw b.raw
  ok := a.ok && b.ok
  val := fun j => a.val j || b.val j
  valid := fun h => (a.valid (Bool.and_eq_true_iff.mp h).1).or (b.valid (Bool.and_eq_true_iff.mp h).2)

def all := a.ok && Nat.beq a.raw (unitWord n)

theorem every (ha : a.all) (hj : j < n) : a.val j := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ha
  exact (a.valid h₁).on (Nat.beq_eq.mp h₂) hj

end Test

namespace Number
variable (a b : Number n)

def le : Test n where
  raw := geq n b.raw a.raw
  ok := a.ok && b.ok
  val := fun j => decide (a.val j ≤ b.val j)
  valid := by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    have hu := a.valid ha
    have hv := b.valid hb
    unfold Flag
    apply (hv.fields.geq_val hu.fields hv.width hu.width).change
    intro i hi
    dsimp only
    rw [← hu.val i hi,← hv.val i hi]
    simp

def lt := (b.le a).flip

def choose (e : Test n) (x y : Number n) : Number n where
  raw := mux e.raw x.raw y.raw
  ok := e.ok && x.ok && y.ok
  val := fun j => bif e.val j then x.val j else y.val j
  valid := by
    intro h
    simp only [Bool.and_eq_true] at h
    have he := e.valid h.1.1
    have hx := x.valid h.1.2
    have hy := y.valid h.2
    apply (he.switch hx.fields hy.fields).code
    · intro j hj;cases e.val j
      · exact hy.width j hj
      exact hx.width j hj
    intro j hj;cases e.val j
    · exact hy.val j hj
    exact hx.val j hj

def low := choose (a.le b) a b
def high := choose (a.le b) b a

