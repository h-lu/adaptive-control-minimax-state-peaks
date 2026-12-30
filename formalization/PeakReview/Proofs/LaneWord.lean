module

public import Statement

/-! Parallel exact arithmetic in disjoint binary fields. The digits are ordinary natural numbers in the kernel. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes


namespace LaneOp
scoped infixl:65 " +ₗ " => Nat.add
scoped infixl:65 " -ₗ " => Nat.sub
scoped infixl:70 " *ₗ " => Nat.mul
scoped infixl:70 " /ₗ " => Nat.div
end LaneOp

open scoped LaneOp

def B := (18446744073709551616 : ℕ)
def M := (18446744073709551615 : ℕ)
def T := (9223372036854775808 : ℕ)
def U := (4611686018427387904 : ℕ)

theorem pb : 0 < B := by decide
theorem bm : B = M+1 := by decide
theorem bt : B = 2*T := by decide
theorem tu : T = 2*U := by decide
theorem base : B = 2^64 := by decide
theorem top : T = 2^63 := by decide
theorem bias : U = 2^62 := by decide

def read (x i : ℕ) := x/B^i%B
def put : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | k+1,f => f 0+B*put k (fun j => f (j+1))

structure Data (n x : ℕ) (f : ℕ → ℕ) : Prop where
  fits : ∀ j, j < n → f j < B
  eq : x = put n f

variable {x y z a b k j : ℕ} {f g h : ℕ → ℕ}

theorem read_next (x j : ℕ) : read x (j+1) = read (x/B) j := by
  unfold read
  rw [Nat.div_div_eq_div_mul,pow_succ']

theorem read_first (x : ℕ) : read x 0 = x%B := by simp [read]

theorem put_read (h : x < B^n) : put n (read x) = x := by
  induction n generalizing x with
  | zero => simp only [pow_zero] at h; exact (Nat.eq_zero_of_le_zero (by omega : x ≤ 0)).symm
  | succ n ih =>
    rw [put,read_first,show (fun j => read x (j+1)) = read (x/B) from funext (read_next x),
      ih (Nat.div_lt_of_lt_mul (by rw [← pow_succ'];exact h)),Nat.mod_add_div]

theorem raw (h : x < B^n) : Data n x (read x) :=
  ⟨fun _ _ => Nat.mod_lt _ pb,(put_read h).symm⟩

theorem Data.tail (h : Data (n+1) x f) : Data n (x/B) (fun i => f (i+1)) := by
  refine ⟨fun i hi => h.fits (i+1) (by omega),?_⟩
  rw [h.eq,put,Nat.add_mul_div_left _ _ pb,Nat.div_eq_of_lt (h.fits 0 (by omega)),zero_add]

theorem Data.digit (h : Data n x f) (hj : j < n) : read x j = f j := by
  induction n generalizing x f j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      rw [read_first,h.eq,put,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h.fits _ hj)]
    | succ j => exact (read_next ..).trans (ih h.tail (by omega))

theorem Data.lt (h : Data n x f) : x < B^n := by
  induction n generalizing x f with
  | zero => rw [h.eq,put,pow_zero]; decide
  | succ n ih =>
    have hk := Nat.mul_le_mul_left B (show x/B+1 ≤ B^n from ih h.tail)
    rw [mul_add,mul_one,← pow_succ'] at hk
    have := Nat.mod_add_div x B
    have := Nat.mod_lt x pb
    omega

theorem Data.change (h : Data n x f) (he : ∀ j, j < n → f j = g j) : Data n x g := by
  refine ⟨fun j hj => he j hj ▸ h.fits _ hj,?_⟩
  rw [h.eq]
  suffices ∀ a : ℕ, ∀ f g : ℕ → ℕ, (∀ j, j < a → f j = g j) → put a f = put a g from
    this _ _ _ he
  intro a
  induction a with
  | zero => intros;rfl
  | succ a ih =>
    intro f g e
    rw [put,put,e 0 (by omega),ih _ (fun j => g (j+1)) (fun j hj => e _ (by omega))]

theorem of_read (hx : x < B^n) (he : ∀ j, j < n → read x j = f j) : Data n x f :=
  (raw hx).change he

theorem zero (n : ℕ) : Data n 0 (fun _ => 0) :=
  of_read (pow_pos pb n) (by simp [read])

theorem Data.uni (ha : Data n x f) (hb : Data n y f) : x = y :=
  ha.eq.trans hb.eq.symm

