module

public import PeakReview.Proofs.SignBit

/-! Exact arithmetic rules for Kronecker substitution of sparse integer polynomials. -/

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

def value (B : ℕ) (w : Expn n) (p : SP n) := code B w p.terms

theorem value_add (p q : SP n) : value B w (p+q) = value B w p + value B w q := by
  apply Int.cast_injective (α := ℝ)
  simp only [value,Int.cast_add,cast_code,add]

theorem value_sub (p q : SP n) : value B w (p-q) = value B w p - value B w q := by
  apply Int.cast_injective (α := ℝ)
  simp only [value,Int.cast_sub,cast_code,sub]

theorem value_mul (p q : SP n) : value B w (p*q) = value B w p * value B w q := by
  apply Int.cast_injective (α := ℝ)
  simp only [value,Int.cast_mul,cast_code,mul]

theorem value_neg (p : SP n) : value B w (-p) = -value B w p := by
  apply Int.cast_injective (α := ℝ)
  simp only [value,Int.cast_neg,cast_code,neg]

theorem value_byInt (c : ℤ) (p : SP n) : value B w (SP.byInt c p) = c * value B w p := by
  apply Int.cast_injective (α := ℝ)
  simp only [value,Int.cast_mul,cast_code,byInt]

theorem value_num (c : ℕ) : value B w (OfNat.ofNat c) = c := by
  apply Int.cast_injective (α := ℝ)
  simp only [value,cast_code,num,Int.cast_natCast]

theorem value_ite {C : Prop} [Decidable C] (p q : SP n) :
    value B w (if C then p else q) = if C then value B w p else value B w q := by
  split <;> rfl

def linear (B : ℕ) (w : Expn n) (v : Fin n → ℤ) :=
  ((List.finRange n).map fun j => (B:ℤ)^w j * v j).sum

theorem value_linear (s : Simplex n) (f : HVec n) :
    value B w (linearSP s f) = linear B w (fun j => hdProd f (s j)) := by
  apply Int.cast_injective (α := ℝ)
  rw [value,cast_code,Sparse.linear,linear,←List.ofFn_eq_map,List.sum_ofFn]
  simp [point]

theorem value_input (s : Simplex n) (i : Fin n) :
    value B w (inputs s i) = linear B w (fun j => s j i) := by
  have h (j : Fin n) : hdProd (atom i) (s j) = s j i := by exact_mod_cast atoms (s j) i
  simp only [inputs,value_linear,h]

