module

public import PeakReview.Proofs.TopPower

/-! Arithmetic with explicit positive denominators for reading the encoded cube substitutions. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

namespace Pack

variable {B : ℕ} {w : Expn n} {l : List (TermZ n)} {k : ℕ}

structure Fraction where
  num : ℤ
  den : ℕ
  pos : 0 < den

namespace Fraction

def real (a : Fraction) := (a.num:ℝ) / a.den

instance (m : ℕ) : OfNat Fraction m := ⟨⟨m,1,by decide⟩⟩
instance : Add Fraction :=
  ⟨fun a b => ⟨a.num*b.den+b.num*a.den,a.den*b.den,Nat.mul_pos a.pos b.pos⟩⟩
instance : Mul Fraction :=
  ⟨fun a b => ⟨a.num*b.num,a.den*b.den,Nat.mul_pos a.pos b.pos⟩⟩
instance : Neg Fraction := ⟨fun a => ⟨-a.num,a.den,a.pos⟩⟩
instance : Sub Fraction := ⟨fun a b => a + -b⟩
instance : Pow Fraction ℕ := ⟨fun a d => ⟨a.num^d,a.den^d,pow_pos a.pos d⟩⟩

theorem num_real (m : ℕ) : real (OfNat.ofNat m) = m := by
  change ((m:ℤ):ℝ) / (↑(1:ℕ) : ℝ) = _
  simp

theorem add_real (a b : Fraction) : real (a+b) = real a + real b := by
  change ((a.num*b.den+b.num*a.den:ℤ):ℝ) / ((a.den*b.den:ℕ):ℝ) = _
  rw [real,real]
  push_cast
  rw [div_add_div _ _ (by exact_mod_cast a.pos.ne') (by exact_mod_cast b.pos.ne'),
    mul_comm (b.num:ℝ) (a.den:ℝ)]

theorem neg_real (a : Fraction) : real (-a) = -real a := by
  change ((-a.num:ℤ):ℝ)/a.den = _
  rw [Int.cast_neg,neg_div]
  rfl

theorem sub_real (a b : Fraction) : real (a-b) = real a - real b := by
  change real (a + -b) = _
  rw [add_real,neg_real,sub_eq_add_neg]

theorem mul_real (a b : Fraction) : real (a*b) = real a * real b := by
  change ((a.num*b.num:ℤ):ℝ) / ((a.den*b.den:ℕ):ℝ) = _
  rw [real,real,div_mul_div_comm]
  push_cast
  rfl

theorem pow_real (a : Fraction) (m : ℕ) : real (a^m) = real a ^ m := by
  change ((a.num^m:ℤ):ℝ) / ((a.den^m:ℕ):ℝ) = _
  rw [real,div_pow]
  push_cast
  rfl

theorem ite_real {P : Prop} [Decidable P] (a b : Fraction) :
    real (if P then a else b) = if P then real a else real b := by split <;> rfl

def integer (a : Fraction) := a.num / (a.den:ℤ)

theorem exact_integer {a : Fraction} {z : ℤ} (h : a.real = z) : a.integer = z := by
  rw [real,div_eq_iff (by exact_mod_cast a.pos.ne')] at h
  exact Int.ediv_eq_of_eq_mul_left (by exact_mod_cast a.pos.ne') (by exact_mod_cast h)

end Fraction

structure Input where
  num : ℕ
  den : ℕ
  pos : 0 < den

def Input.fr (a : Input) : Fraction := ⟨a.num,a.den,a.pos⟩
def Input.reduce (a : Input) : Input := ⟨a.num,a.num+a.den,by have := a.pos;omega⟩

theorem Input.nonneg (a : Input) : 0 ≤ a.fr.real := by
  simp only [Input.fr,Fraction.real,Int.cast_natCast]
  positivity

theorem Input.reduced (a : Input) : a.reduce.fr.real = a.fr.real/(a.fr.real+1) := by
  have hp : 0 < (a.den:ℝ) := by exact_mod_cast a.pos
  simp only [Input.fr,Fraction.real,Int.cast_natCast,Input.reduce,Nat.cast_add]
  field_simp

abbrev Expression (n : ℕ) := (Fin n → Input) → Fraction

def Reads (f : Expression n) (p : SP n) :=
  ∀ x, (f x).real = p.value (fun i => (x i).fr.real)

def substitute (f : Expression n) (j : Fin n) (d : ℕ) : Expression n :=
  fun x => f (Function.update x j (x j).reduce) * ((x j).fr+1)^d

def atWeight (B : ℕ) (w : Expn n) (f : Expression n) :=
  (f (fun j => ⟨B^w j,1,by decide⟩)).integer

variable {f : Expression n}

theorem Reads.atWeight_eq (h : Reads f p) (B : ℕ) (w : Expn n) :
    atWeight B w f = code B w p.terms := by
  apply Fraction.exact_integer
  rw [h,cast_code]
  simp [Input.fr,Fraction.real]
  rfl

theorem Reads.step (h : Reads f p) (j : Fin n) :
    Reads (substitute f j (deg j p.terms 0)) (p.bernsteinStep j) := by
  intro x
  have hh : (fun i => (Function.update x j (x j).reduce i).fr.real) =
      Function.update (fun i => (x i).fr.real) j ((x j).fr.real / ((x j).fr.real+1)) := by
    ext i
    by_cases hi : i = j
    · simp only [hi,Function.update_self,Input.reduced]
    simp only [Function.update_of_ne hi]
  rw [substitute,Fraction.mul_real,Fraction.pow_real,Fraction.add_real,
    Fraction.num_real 1,Nat.cast_one,h,hh,Sparse.step]
  have := (x j).nonneg
  linarith

