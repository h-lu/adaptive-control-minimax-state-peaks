module

public import PeakReview.Proofs.ScalarCase
public import PeakReview.Proofs.Polynomial

/-! Realization, prediction intervals and values. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Equations (1.1), (1.3). Exact reconstruction, including a zero tail. -/
theorem Target.histories :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F →
  ∀ (x : Vec n) (K : Policy n) (h : List (Vec n)), h.head? = some x →
    (populated (rowsAt F K h) ↔ realizes F x K h) ∧
    (∀ A : Plant n, fits (rowsAt F K h) A ↔
      fits F A ∧ ∃ w : Noise n, legal w ∧ path K A w x (h.length - 1) = h) ∧
    (populated (rowsAt F K h) → good D (rowsAt F K h)) ∧
    ∀ z : Vec n, rowsAt F K (h ++ [z]) =
      update (rowsAt F K h) (lastState h) (z - K h) := by
  exact Proof.histories

/-- A single completion for the whole infinite history, even at a tangent slab. -/
theorem Target.onePlant :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F →
  ∀ (x : Vec n) (K : Policy n) (v : ℕ → Vec n), v 0 = x →
    ((∀ t, populated (rowsAt F K (segment v t))) ↔
     ∃ (A : Plant n) (w : Noise n), fits F A ∧ legal w ∧
       ∀ t, path K A w x t = segment v t) := by
  exact Proof.onePlant

/-- The generic compiler replays its own past actions. -/
theorem Target.compile :
  ∀ n : ℕ, ∀ (R : List (Observation n) → Vec n → Vec n) (h : List (Vec n)),
    fromRule R h = R (past (fromRule R) h) (lastState h) := by
  exact Proof.compile

/-- Actual row sets in Definition 1.1 and in the short-memory variant of Theorem 1.3. -/
theorem Target.midpointActions :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ (A : Plant n) (w : Noise n),
  fits (prior n D) A → legal w → ∀ t : ℕ,
    let run := fun K : Policy n => path K A w 0 t
    (∀ K : Policy n, good D (rowsAt (prior n D) K (run K)) ∧
      fits (rowsAt (prior n D) K (run K)) A) ∧
    (let K := functional n D
     K (run K) = predict (rowsAt (prior n D) K (run K)) (lastState (run K))) ∧
    (let K := coefficient n D
     K (run K) = coefficients (rowsAt (prior n D) K (run K)) (lastState (run K))) ∧
    (let K := recent n D
     let F := posterior (prior n D) ((past K (run K)).drop (t - n))
     good D F ∧ fits F A ∧ K (run K) = predict F (lastState (run K))) := by
  exact Proof.midpointActions

/-- Equation (2.1), both directions, and the actual prediction diameter. -/
theorem Target.pair :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ o : List (Observation n),
  let F := posterior (prior n D) o
  populated F → ∀ (i : Fin n) (x : Vec n),
    (∀ m d : Vec n, (m+d ∈ F i ∧ m-d ∈ F i) ↔
      (∀ j, |m j| + |d j| ≤ D) ∧
      ∀ r ∈ o, |r.residual i - dotProduct m r.regressor| + |dotProduct d r.regressor| ≤ 1) ∧
    evals (F i) x = Set.Icc (sInf (evals (F i) x)) (sSup (evals (F i) x)) ∧
    IsGreatest {v : ℝ | ∃ m d : Vec n, m+d ∈ F i ∧ m-d ∈ F i ∧ v = |dotProduct d x|}
      (rad (evals (F i) x)) := by
  exact Proof.pair

/-- Finiteness is required for values, not for arbitrary unbounded policies. -/
theorem Target.values :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D →
    Nonempty (Policy n) ∧ (∃ A, fits (prior n D) A) ∧ (∃ w : Noise n, legal w) ∧
    V n 0 D = 0 ∧ V n 1 D = 1 ∧ Monotone (fun T => V n T D) ∧
    (∀ T, V n T D ≤ gamma n D ∧ V n T D ≠ ⊤) ∧
    1 ≤ gamma n D ∧ gamma n D ≠ ⊤ ∧
    (∀ K : Policy n, peak D K = ⨆ T, through D K T) ∧
    (D = 0 → gamma n D = 1 ∧ peak D (fun _ : List (Vec n) => 0) = 1) := by
  exact Proof.values

/-- Scalar convention, including zero uncertainty. -/
theorem Target.scalar :
  ∀ D : ℝ, 0 ≤ D → gamma 1 D = ENNReal.ofReal (1+D) ∧
    peak D (functional 1 D) = gamma 1 D ∧ peak D (coefficient 1 D) = gamma 1 D := by
  exact Proof.scalar
