module

public import PeakReview.Proofs.LaneTimes

/-! Correcting a negative numerator before the unsigned division implements Euclidean rounding, including exact divisibility and either sign of denominator. -/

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


def nz (a : ℤ) := decide (0 < a.natAbs)

def unsignedNum (a b : ℤ) :=
  bif nz b then a.natAbs - (negative a).toNat else 0
def unsignedDen (b : ℤ) := b.natAbs + (!nz b).toNat

def unsignedQuot (a b : ℤ) := unsignedNum a b / unsignedDen b +
  (bif nz b then (negative a).toNat else 0)

theorem neg_as_true (a : ℕ) : negative (Int.negSucc a) = true := decide_eq_true (by omega)
theorem neg_as_false (a : ℕ) : negative (Int.ofNat a) = false := decide_eq_false (by change ¬ (a:ℤ) < 0;omega)
theorem nz_as_true (a : ℕ) : nz (Int.negSucc a) = true := decide_eq_true (by omega)
theorem nz_succ (a : ℕ) : nz (Int.ofNat (a+1)) = true := decide_eq_true (by change 0 < a+1;omega)

theorem sign_quot (a b : ℤ) :
    bySign (negative a ^^ negative b) (unsignedQuot a b) = a/b := by
  cases b with
  | ofNat b =>
    cases b with
    | zero => simp [unsignedQuot,unsignedNum,unsignedDen,nz,bySign,negative]
    | succ b =>
      cases a with
      | ofNat a => rfl
      | negSucc a =>
        have he : Int.negSucc a / (↑(b+1):ℤ) = Int.negSucc (a/(b+1)) :=
          Int.negSucc_ediv_ofNat_succ
        simp only [unsignedQuot,unsignedNum,unsignedDen,nz_succ,neg_as_true,neg_as_false]
        change -(↑(a/(b+1)+1):ℤ) = Int.negSucc a / (↑(b+1):ℤ)
        rw [he]
        omega
  | negSucc b =>
    have hh : a / Int.negSucc b = -(a/(↑(b+1):ℤ)) := by rw [Int.negSucc_eq,Int.ediv_neg];simp
    rw [hh]
    cases a with
    | ofNat a =>
      simp only [unsignedQuot,unsignedNum,unsignedDen,nz_as_true,neg_as_true,neg_as_false]
      rfl
    | negSucc a =>
      rw [Int.negSucc_ediv_ofNat_succ]
      simp only [unsignedQuot,unsignedNum,unsignedDen,nz_as_true,neg_as_true]
      change (↑(a/(b+1)+1):ℤ) = -Int.negSucc (a/(b+1))
      omega

def nonzero (n y : ℕ) := geq n y (unitWord n)
def numWord (n x y : ℕ) :=
  gate (magnitude n x -ₗ minus n x) (nonzero n (magnitude n y))
def denWord (n y : ℕ) :=
  let b := magnitude n y
  b +ₗ negBit n (nonzero n b)

theorem Code.abs_lt (hx : Code n x r) (j : ℕ) (hj : j < n) : (r j).natAbs < T := by
  have := hx.range hj
  have := tu
  have h : 0 < U := by decide
  omega

theorem Code.nzflag (hx : Code n x r) :
    Flag n (nonzero n (magnitude n x)) (fun j => nz (r j)) := by
  have h := hx.abs.geq_val (ones n) hx.abs_lt (fun _ _ => by decide)
  unfold Flag
  apply (show Data n _ _ from h).change
  intro j hj;rfl

theorem Code.num (hx : Code n x r) (hy : Code n y s) :
    Data n (numWord n x y) (fun i => unsignedNum (r i) (s i)) := by
  apply hy.nzflag.gate
  apply hx.abs.sub hx.neg
  intro j hj
  unfold negative
  by_cases h : r j < 0
  · simp only [decide_eq_true h,Bool.toNat_true];omega
  simp [h]

theorem Code.den (hy : Code n y s) (hh : holds n 31 (magnitude n y)) :
    Data n (denWord n y) (fun i => unsignedDen (s i)) ∧
      ∀ i, i < n → 0 < unsignedDen (s i) ∧ unsignedDen (s i) < H := by
  have hb : ∀ i, i < n → 0 < unsignedDen (s i) ∧ unsignedDen (s i) < H := by
    intro i hi
    have he := hy.abs.short (by decide) hh i hi
    unfold unsignedDen nz
    by_cases h : 0 < (s i).natAbs
    · simp [h,high];exact he
    have hz : (s i).natAbs = 0 := by omega
    simp [hz,H]
  exact ⟨hy.abs.add hy.nzflag.not (fun i hi => (hb i hi).2.trans (by decide)),hb⟩

