module

public import PeakReview.Proofs.SmallFiles

/-! The uncorrected trace in the full and bounded implementations. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Store

variable {A : Plant 2} {w : Noise 2} {m : Memory} {f : Files} {B : Rows 2}
  {k l t : ℕ} {step : Step} {v : Point}

open Coeff

theorem info_zero (D : ℝ) (K : Policy 2) (A : Plant 2) (w : Noise 2) :
    info D K A w 0 = prior 2 D := rows_zero K _ _

theorem info_strip (hk : k ≤ t) (hp : p ∈ info D K A w (t+1) i) :
    |p ⬝ᵥ state K A w 0 k - (state K A w 0 (k+1)-command K A w k) i| ≤ 1 := by
  have he : p ∈ info D K A w (k+1) i := info_sub (Nat.succ_le_succ hk) i hp
  rw [info_succ] at he
  exact he.2

theorem plain_command (hD : 0 < D) (ha : fits (prior 2 D) A) (hw : legal w) (t : ℕ) :
    (atStep D plainStep A w t).u = coefficients (saved D plainStep A w t) (pos D plainStep A w t) := by
  have hp := pop_of_fits (plain_short.retains ha hw t)
  cases t with
  | zero =>
    rw [initial,prior_coefficients hD.le];rfl
  | succ t =>
    rw [saved] at hp ⊢
    rw [next] at hp ⊢
    exact ite_eq_left hp

theorem full_command (ha : fits (prior 2 D) A) (hw : legal w) (t : ℕ) :
    let K := coefficient 2 D
    command K A w t = coefficients (info D K A w t) (state K A w 0 t) :=
  coefficient_eq (pop_of_fits (fits_path _ _ ha hw _))

theorem coeffTrace : Claim.coeffTrace := by
  intro D hD hd A w ha hw b t
  cases b with
  | false =>
    let K := coefficient 2 D
    change Tape.trace ⟨D,A,w,state K A w 0,info D K A w⟩ t
    refine ⟨hD,hd,hw,rfl,info_zero ..,fun k _ => ⟨info_good hD.le K ha hw k,
      fits_path K _ ha hw k⟩,?_⟩
    intro k _
    have hc : command K A w k = coefficients (info D K A w k) (state K A w 0 k) :=
      full_command ha hw k
    refine ⟨?_,fun i j => Set.image_mono (info_sub (Nat.le_succ k) i),?_⟩
    · change state K A w 0 (k+1) = A *ᵥ _ + coefficients _ _ + _
      rw [←hc];exact state_succ ..
    intro j hj i p hp
    have hb := info_strip (K := K) (D := D) (A := A) (w := w) (i := i) hj.2 hp
    rw [show command K A w j = _ from full_command ha hw j] at hb
    exact hb
  | true =>
    let X := pos D plainStep A w
    let F := saved D plainStep A w
    change Tape.trace ⟨D,A,w,X,F⟩ t
    refine ⟨hD,hd,hw,rfl,initial ..,fun k _ => ⟨plain_short.good ha hw k,
      plain_short.retains ha hw k⟩,?_⟩
    intro k _
    refine ⟨?_,plain_short.projects ha hw k,?_⟩
    · have hc := play D plainStep A w k
      rw [plain_command hD ha hw] at hc
      exact hc
    intro j hj i p hp
    have hb := plain_short.strips (D := D) (A := A) (w := w) hj i hp
    rw [plain_command hD ha hw] at hb
    exact hb

