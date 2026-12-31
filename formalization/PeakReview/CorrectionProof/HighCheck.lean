module

public import PeakReview.CorrectionProof.Cover

/-!
Additional leaf tests used only by oneCorrection. As in the original
high-slope check, all quantities are exact fractions of naturals with
positive denominators. Tags select sufficient conditions, never outcomes.
-/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.CorrectionProof

open FastBox

namespace Test

variable (B : Upper) (M N : Fr)

def improve : Fr :=
  if B.zeta M < 3/4 then min M (4/3 + 4/3 * (4/3) * B.zeta M) else M

def gap := 1 - 2 * B.f + B.f / B.e
def minimumM := (B.s - 1) / gap B
def cap := min B.F (B.Z / (B.s * minimumM B))
def alpha := B.s / (2 * M)
def baseLoss := alpha B M * (B.s - 1 - 2 * (1 - B.e) * N)
def offset := B.rate M N * (2 * B.f * minimumM B + B.s - 3) / 2

def fitsLine (A b d : Fr) : Bool :=
  let k := 1 - b
  let t := 3/4 + B.S + b - d
  decide (0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ t ∧
    k * B.g + B.E * t ≤ 7/2 ∧
    quad (B.g + k * B.S) B.S A + B.E * t ≤ 7/2)

def choose (A : Fr) (i : ℕ) : Bool :=
  if i = 0 then B.pass (B.L M N) A
  else if i = 1 then fitsLine B A (B.rate M N) 0
  else fitsLine B A (alpha B M) (baseLoss B M N)

def sameSign (i : ℕ) : Bool :=
  if i < 10 then B.pass (max (B.L M N)
    (B.rate M N * (2 * B.f * minimumM B + B.s - 2 - B.H) / 2)) B.F
  else fitsLine B B.F ((3 * alpha B M - B.rate M N / 2) / 4)
    ((3 * baseLoss B M N + offset B M N) / 4)

def resolve (i : ℕ) : Bool :=
  if i < 7 then choose B M N B.F (i - 4)
  else sameSign B M N i && choose B M N (cap B) ((i - 7) % 3)

def extra (i : ℕ) : Bool :=
  decide (1 ≤ 2 * B.e ∧ 1 < B.s ∧ 0 < gap B ∧ B.Y < 3/4 + B.f * B.s) &&
    let m := improve B (improve B B.M₀)
    resolve B m (max (B.shrinkN m) (1/1000000)) i

end Test

/-- Tag 4 calls the original high leaf evaluator. Tags 5 and 6 use a
single line. Larger tags require both alternatives of the sign split. -/
def highCheck (tag : ℕ) (c : Rect 4) : Bool :=
  if tag = 4 then Direct.topTest c else Test.extra ⟨c⟩ tag

def upperJob : Job 3 := ⟨highCheck, top⟩

end StatePeaks.Proof.CorrectionProof
