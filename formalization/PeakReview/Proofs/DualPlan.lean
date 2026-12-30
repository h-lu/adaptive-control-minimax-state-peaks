module

public import PeakReview.Proofs.DualBox

/-! A proof tree checks nonnegative integer multiples of fixed inequalities, dyadic bounds and products of pairs of dyadic bounds. A split always checks both of the closed half boxes. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Dual


abbrev Bank := ℕ → Row
def Sound (p : Point) (f : Bank) := ∀ i, Good p (f i)

/-- There is no reliance on the generator using canonical indices. -/
def get (f : Bank) (b : Box) (k : ℕ) : Row :=
  bif Nat.blt k 512 then f k
  else bif Nat.blt k 576 then bound b (Nat.mod k 64)
  else corner b (Nat.mod k 64) (Nat.mod (Nat.div (Nat.sub k 576) 64) 64)

/-- One unsigned 64-bit field per term. The low thirteen bits address the
inequality. Six bits shift an unsigned 45-bit mantissa by an exact power of two. -/
def term (f : Bank) (b : Box) (k : ℕ) : Row :=
  (get f b (Nat.land k 8191)).times
    (Nat.shiftLeft (Nat.land (Nat.shiftRight k 19) 35184372088831)
      (Nat.land (Nat.shiftRight k 13) 63))

def collect (f : Bank) (b : Box) : ℕ → ℕ → Row → Row
  | 0,_,r => r
  | j+1,k,r => collect f b j (Nat.shiftRight k 64) (r.plus (term f b k))

def verify (f : Bank) (b : Box) (k : ℕ) : Bool :=
  Row.refutes count (collect f b (Nat.land k 255) (Nat.shiftRight k 8) Row.blank)

inductive Plan
  | tip (k : ℕ)
  | cut (i v : ℕ) (l r : Plan)

def run (f : Bank) : Plan → Box → Bool
  | .tip k, b => verify f b k
  | .cut i v l r, b => run f l (setHi b i v) && run f r (setLo b i v)

variable {p : Point} {b : Box} {f : Bank} {x : Row} (hp : Proper p) (hf : Sound p f)

include hp hf
theorem get_ok (hb : Inside p b) (k : ℕ) : Good p (get f b k) := by
  simp only [get,Bool.cond_eq_ite]
  split
  · exact hf _
  split
  · exact bound_valid hp hb (Nat.mod_lt _ (by decide))
  exact corner_valid hp hb (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem collect_ok (hb : Inside p b) (hx : Good p x) (n k : ℕ) :
    Good p (collect f b n k x) := by
  induction n generalizing x k with
  | zero => exact hx
  | succ n ih =>
    rw [collect]
    exact ih (hx.plus ((get_ok hp hf hb _).times _)) _

theorem verify_ok (hb : Inside p b) {k} (he : verify f b k) : False :=
  refute hp (collect_ok hp hf hb (Row.blank_ok _) _ _) he

theorem run_ok {a : Plan} (hb : Inside p b) (he : run f a b) : False := by
  induction a generalizing b with
  | tip k => exact verify_ok hp hf hb he
  | cut i v l r il ir =>
    rw [run,Bool.and_eq_true] at he
    rcases hb.split i v with h|h
    · exact il h he.1
    exact ir h he.2

