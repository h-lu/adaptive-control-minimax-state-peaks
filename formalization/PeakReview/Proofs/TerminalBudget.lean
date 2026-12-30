module

public import PeakReview.Proofs.TerminalSubs

/-! A uniform allocation of 144 cuts works for all 32 terminal roots. A failure implies either an undecided small input or an endpoint split on a still smaller output. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Depth

open Check


def W : Fin 9 → ℤ := ![3,3,5,5,5,5,6,6,12]
def allocation : Fin 9 → ℕ := ![15,15,17,17,18,18,15,15,14]

theorem w_pos : ∀ j, 0 < W j := by decide
theorem w_cap : ∀ j, W j ≤ 12 := by decide
theorem allocated : ∑ j, allocation j = 144 := by decide

set_option maxHeartbeats 2000000 in
theorem input_bounds : ∀ i : Fin 32, ∀ j : Fin 9,
    let c := termRoot i
    (c j).lo ≤ (c j).hi ∧ length (c j) ≤ 250 / W j * (2:ℤ)^(allocation j) := by
  decide +kernel

theorem input_budget (i : Fin 32) : budget W 250 144 (termRoot i) :=
  ⟨allocation,allocated.le,fun j => (input_bounds i j).2⟩

theorem input_root (i : Fin 32) : subcell (termRoot i) (termRoot i) :=
  fun j => ⟨le_rfl,(input_bounds i j).1,le_rfl⟩

def clear (i : Fin 32) (w : ℤ) : Prop :=
  ∀ c : Cell 9, subcell (termRoot i) c → narrow W w c → termContract i c = none

def endpoints (i : Fin 32) : Prop :=
  ∀ c t : Cell 9, subcell (termRoot i) c → termContract i c = some t →
    ¬ narrow W 250 c → narrow W 12 t → 1 < length (t (pivotI W t))

theorem sufficient {i : Fin 32} (ha : clear i 250) (hb : endpoints i) :
    verifyTree (termNode i) 144 (termRoot i) = true := by
  have hf : contracts (termRoot i) (termContract i) := fun _ _ _ he => subTerm he
  have he : termNode i = step W (termContract i) := by
    funext t; unfold termNode step W; cases termContract i t <;> rfl
  rw [he]
  refine from_budget w_pos hf ?_ (input_root i) (input_budget i)
  intro c t hc he
  have h₁ : ¬ narrow W 250 c := by
    intro hh
    rw [ha c hc hh] at he; contradiction
  refine ⟨h₁,?_⟩
  by_contra! hl
  apply hl.not_gt
  apply hb c t hc he h₁
  intro j
  apply (best W t j).trans
  exact (mul_le_of_le_one_right (w_pos _).le hl).trans (w_cap _)

theorem of_small (ha : ∀ i, clear i 250) (hb : ∀ i, endpoints i) : Claim.termTrees :=
  fun i => sufficient (ha i) (hb i)

theorem tiny_coords {t : Cell 9} (h : narrow W 250 t) :
    ∀ j, length (t j) ≤ (![83,83,50,50,50,50,41,41,20] : Fin 9 → ℤ) j := by
  intro j
  have he : length (t j) ≤ 250/W j := by
    rw [Int.le_ediv_iff_mul_le (w_pos j),mul_comm]; exact h j
  exact he.trans_eq ((show ∀ i : Fin 9, 250/W i =
    (![83,83,50,50,50,50,41,41,20] : Fin 9 → ℤ) i by decide) j)

