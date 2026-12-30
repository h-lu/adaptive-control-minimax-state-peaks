module

public import PeakReview.Proofs.Witness

/-! All prior prediction errors on the actual causal trajectory. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

def info (D : ℝ) (K : Policy n) (A : Plant n) (w : Noise n) (t : ℕ) :=
  rowsAt (prior n D) K (path K A w 0 t)

def command (K : Policy n) (A : Plant n) (w : Noise n) (t : ℕ) := K (path K A w 0 t)

variable {D : ℝ} {K : Policy n} {A B C : Plant n} {w : Noise n} {i j : ℕ}

theorem info_succ (D : ℝ) (K : Policy n) (A : Plant n) (w : Noise n) (i : ℕ) :
    info D K A w (i+1) = update (info D K A w i) (state K A w 0 i)
      (state K A w 0 (i+1) - command K A w i) := by
  unfold info
  rw [path_succ,rows_snoc _ _ (path_ne _ _ _ _ _)]
  rfl

theorem info_sub (h : j ≤ i) (l : Fin n) : info D K A w i l ⊆ info D K A w j l := by
  induction i,h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ i _ ih => rw [info_succ];exact fun _ ha => ih ha.1

theorem info_prior (ha : fits (info D K A w i) B) : fits (prior n D) B :=
  fun l => (ha l).1

theorem info_residual (ha : fits (info D K A w i) B) (hj : j < i) :
    ‖state K A w 0 (j+1) - command K A w j - B *ᵥ state K A w 0 j‖ ≤ 1 := by
  have hb : fits (info D K A w (j+1)) B := fun l => info_sub hj l (ha l)
  rw [info_succ] at hb
  exact (fits_update.mp hb).2

theorem info_difference (hb : fits (info D K A w i) B) (hc : fits (info D K A w i) C)
    (hj : j < i) : ‖(B-C) *ᵥ state K A w 0 j‖ ≤ 2 := by
  let y := state K A w 0 (j+1) - command K A w j
  rw [sub_mulVec,show ∀ x z : Vec n, x-z=(y-z)-(y-x) by intros;abel]
  exact (norm_sub_le _ _).trans ((add_le_add (info_residual hc hj) (info_residual hb hj)).trans
    (by norm_num))

theorem info_good (hD : 0 ≤ D) (K : Policy n) (ha : fits (prior n D) A) (hw : legal w) (t : ℕ) :
    good D (info D K A w t) := good_path K 0 (prior_good n hD) ha hw t

