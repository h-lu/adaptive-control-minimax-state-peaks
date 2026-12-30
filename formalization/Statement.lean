module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Computability.Partrec
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Minimax state peaks in adaptive control

Candidate statements for Haibo Lu's article of December 27, 2026.
Each Claim is a proposition to be proved. No manuscript result is assumed.
Indices in Fin n start at zero. Norms on real coordinate functions are maximum norms.
-/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

-- part Space
/-- Columns and rows use the same coordinates. -/
abbrev Vec (n : ℕ) := Fin n → ℝ
/-- An n by n real matrix acting on the left of a state. -/
abbrev Plant (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
/-- Possible rows, one set per state component. Choices are independent across rows. -/
abbrev Rows (n : ℕ) := Fin n → Set (Vec n)

/-- Closed coordinate cube of radius D. -/
def box (n : ℕ) (D : ℝ) : Set (Vec n) := {a | ∀ i, |a i| ≤ D}
/-- The same coefficient cube for every row. -/
def prior (n : ℕ) (D : ℝ) : Rows n := fun _ => box n D
/-- All rows of one matrix lie in the respective sets. -/
def fits (F : Rows n) (A : Plant n) : Prop := ∀ i, A i ∈ F i

-- part Play
/-- The list contains x₀ through the current xₜ, in order. No restriction on the
function's range or regularity. Its value on [] never enters a play. -/
abbrev Policy (n : ℕ) := List (Vec n) → Vec n
/-- A whole disturbance sequence indexed from time zero. -/
abbrev Noise (n : ℕ) := ℕ → Vec n
/-- The infinity norm of each individual disturbance is at most one. -/
def legal (w : Noise n) : Prop := ∀ t, ‖w t‖ ≤ 1

/-- Current state, with zero as an unused default for the empty history. -/
def lastState (h : List (Vec n)) : Vec n := h.getLastD 0

/-- A single A and a whole disturbance stream are parameters of the recursion. -/
def path (K : Policy n) (A : Plant n) (w : Noise n) (x : Vec n) : ℕ → List (Vec n)
  | 0 => [x]
  | t+1 =>
    let h := path K A w x t
    h ++ [A *ᵥ lastState h + K h + w t]

/-- State at time t for the prescribed initial state, matrix, policy and disturbances. -/
def state (K : Policy n) (A : Plant n) (w : Noise n) (x : Vec n) (t : ℕ) : Vec n :=
  lastState (path K A w x t)

-- part Costs
/-- The policy is fixed outside both adversarial suprema. -/
def allCost (F : Rows n) (x : Vec n) (K : Policy n) : ℝ≥0∞ :=
  ⨆ A : {B // fits F B}, ⨆ w : {v : Noise n // legal v}, ⨆ t : ℕ,
    ENNReal.ofReal ‖state K A.val w.val x t‖

/-- Peak including both the initial state and the state after T transitions. -/
def cost (F : Rows n) (x : Vec n) (K : Policy n) (T : ℕ) : ℝ≥0∞ :=
  ⨆ A : {B // fits F B}, ⨆ w : {v : Noise n // legal v}, ⨆ t : Fin (T+1),
    ENNReal.ofReal ‖state K A.val w.val x t.val‖

/-- Infimum of all-time peaks over deterministic history laws. -/
def allValue (F : Rows n) (x : Vec n) : ℝ≥0∞ := ⨅ K : Policy n, allCost F x K
/-- Infimum of peaks through time T over the same class of laws. -/
def value (F : Rows n) (x : Vec n) (T : ℕ) : ℝ≥0∞ := ⨅ K : Policy n, cost F x K T

/-- All-time peak from rest under the entry bound D. -/
def peak (D : ℝ) (K : Policy n) := allCost (prior n D) 0 K
/-- Finite peak from rest under the entry bound D. -/
def through (D : ℝ) (K : Policy n) (T : ℕ) := cost (prior n D) 0 K T
/-- All-time minimax peak from rest. -/
def gamma (n : ℕ) (D : ℝ) := allValue (prior n D) 0
/-- Minimax peak from rest through time T, inclusive. -/
def V (n T : ℕ) (D : ℝ) := value (prior n D) 0 T

-- part RowTests
/-- Intersect each row with the new unit observation strip for residual y. -/
def update (F : Rows n) (x y : Vec n) : Rows n :=
  fun i => {a ∈ F i | |dotProduct a x - y i| ≤ 1}

/-- Every row admits at least one possible coefficient vector. -/
def populated (F : Rows n) : Prop := ∀ i, (F i).Nonempty

/-- Nonempty compact convex row factors contained in the prior. -/
def good (D : ℝ) (F : Rows n) : Prop :=
  ∀ i, (F i).Nonempty ∧ IsCompact (F i) ∧ Convex ℝ (F i) ∧ F i ⊆ box n D

-- part Posterior
/-- A completed transition, stored as a regressor and the next state minus the applied control. -/
structure Observation (n : ℕ) where
  regressor : Vec n
  residual : Vec n

/-- Completed transitions only. The residual subtracts the action on the actual prefix. -/
def past (K : Policy n) (h : List (Vec n)) : List (Observation n) :=
  (List.range (h.length - 1)).map fun j =>
    ⟨h[j]?.getD 0, h[j+1]?.getD 0 - K (h.take (j+1))⟩

/-- Intersection of the starting rows with every recorded observation strip. -/
def posterior (F : Rows n) (o : List (Observation n)) : Rows n :=
  fun i => {a ∈ F i | ∀ r ∈ o, |dotProduct a r.regressor - r.residual i| ≤ 1}

/-- Feasible rows after replaying the policy on the given state history. -/
def rowsAt (F : Rows n) (K : Policy n) (h : List (Vec n)) :=
  posterior F (past K h)

/-- Compile a rule on observation records into a function of states only.
No arbitrary controls can be inserted into this reconstruction. -/
def fromRule (R : List (Observation n) → Vec n → Vec n) : Policy n := fun h =>
  let o := (List.range (h.length - 1)).foldl (fun a j =>
    let x := h[j]?.getD 0
    a ++ [⟨x, h[j+1]?.getD 0 - R a x⟩]) []
  R o (lastState h)

-- part Projections
/-- Unit coordinate vector with its one at index i. -/
def axis (i : Fin n) : Vec n := fun j => if j = i then 1 else 0
/-- Image of a row set under evaluation at x. -/
def evals (S : Set (Vec n)) (x : Vec n) : Set ℝ := (fun a => dotProduct a x) '' S
/-- Midpoint of the two extremal values of a nonempty bounded set. -/
def mid (I : Set ℝ) : ℝ := (sSup I + sInf I) / 2
/-- Half the distance between the extremal values of a nonempty bounded set. -/
def rad (I : Set ℝ) : ℝ := (sSup I - sInf I) / 2
/-- Coordinate midpoints of a row set. -/
def center (S : Set (Vec n)) : Vec n := fun j => mid (evals S (axis j))

/-- Negatives of the midpoints of the prediction intervals. -/
def predict (F : Rows n) (x : Vec n) : Vec n :=
  fun i => -mid (evals (F i) x)
/-- Negatives of the predictions by the coordinate centers. -/
def coefficients (F : Rows n) (x : Vec n) : Vec n :=
  fun i => -dotProduct (center (F i)) x

-- part Midpoints
/-- Arbitrarily use zero if a row is empty. The plays in (1.1) avoid that case. -/
def onRows (F : Rows n) (action : Rows n → Vec n → Vec n) (x : Vec n) : Vec n :=
  if populated F then action F x else 0

-- part FullMid
/-- Functional midpoint law with every completed observation. -/
def functional (n : ℕ) (D : ℝ) : Policy n :=
  fromRule fun o x => onRows (posterior (prior n D) o) predict x

/-- Coefficient midpoint law with every completed observation. -/
def coefficient (n : ℕ) (D : ℝ) : Policy n :=
  fromRule fun o x => onRows (posterior (prior n D) o) coefficients x

/-- Functional midpoint law retaining only the last n completed transitions. -/
def recent (n : ℕ) (D : ℝ) : Policy n :=
  fromRule fun o x =>
    onRows (posterior (prior n D) (o.drop (o.length - n))) predict x

-- part Realization
/-- Feasibility from one starting state, even for an arbitrary information state. -/
def realizes (F : Rows n) (x : Vec n) (K : Policy n) (h : List (Vec n)) : Prop :=
  ∃ (A : Plant n) (w : Noise n), fits F A ∧ legal w ∧
    path K A w x (h.length - 1) = h ∧ ∀ j, h.length - 1 ≤ j → w j = 0

/-- Prefix through the state at time t. -/
def segment (v : ℕ → Vec n) (t : ℕ) := (List.range (t+1)).map v

/-- All next residuals possible for some choice in each row and a unit disturbance. -/
def observations (F : Rows n) (x : Vec n) : Set (Vec n) :=
  {y | ∀ i, ∃ a ∈ F i, |dotProduct a x - y i| ≤ 1}

-- part ModelTargets
/-- Equations (1.1), (1.3). Exact reconstruction, including a zero tail. -/
def Claim.histories : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F →
  ∀ (x : Vec n) (K : Policy n) (h : List (Vec n)), h.head? = some x →
    (populated (rowsAt F K h) ↔ realizes F x K h) ∧
    (∀ A : Plant n, fits (rowsAt F K h) A ↔
      fits F A ∧ ∃ w : Noise n, legal w ∧ path K A w x (h.length - 1) = h) ∧
    (populated (rowsAt F K h) → good D (rowsAt F K h)) ∧
    ∀ z : Vec n, rowsAt F K (h ++ [z]) =
      update (rowsAt F K h) (lastState h) (z - K h)

/-- A single completion for the whole infinite history, even at a tangent slab. -/
def Claim.onePlant : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F →
  ∀ (x : Vec n) (K : Policy n) (v : ℕ → Vec n), v 0 = x →
    ((∀ t, populated (rowsAt F K (segment v t))) ↔
     ∃ (A : Plant n) (w : Noise n), fits F A ∧ legal w ∧
       ∀ t, path K A w x t = segment v t)

/-- The generic compiler replays its own past actions. -/
def Claim.compile : Prop :=
  ∀ n : ℕ, ∀ (R : List (Observation n) → Vec n → Vec n) (h : List (Vec n)),
    fromRule R h = R (past (fromRule R) h) (lastState h)

/-- Actual row sets in Definition 1.1 and in the short-memory variant of Theorem 1.3. -/
def Claim.midpointActions : Prop :=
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
     good D F ∧ fits F A ∧ K (run K) = predict F (lastState (run K)))

/-- Equation (2.1), both directions, and the actual prediction diameter. -/
def Claim.pair : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ o : List (Observation n),
  let F := posterior (prior n D) o
  populated F → ∀ (i : Fin n) (x : Vec n),
    (∀ m d : Vec n, (m+d ∈ F i ∧ m-d ∈ F i) ↔
      (∀ j, |m j| + |d j| ≤ D) ∧
      ∀ r ∈ o, |r.residual i - dotProduct m r.regressor| + |dotProduct d r.regressor| ≤ 1) ∧
    evals (F i) x = Set.Icc (sInf (evals (F i) x)) (sSup (evals (F i) x)) ∧
    IsGreatest {v : ℝ | ∃ m d : Vec n, m+d ∈ F i ∧ m-d ∈ F i ∧ v = |dotProduct d x|}
      (rad (evals (F i) x))

-- part ValueTargets
/-- Finiteness is required for values, not for arbitrary unbounded policies. -/
def Claim.values : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D →
    Nonempty (Policy n) ∧ (∃ A, fits (prior n D) A) ∧ (∃ w : Noise n, legal w) ∧
    V n 0 D = 0 ∧ V n 1 D = 1 ∧ Monotone (fun T => V n T D) ∧
    (∀ T, V n T D ≤ gamma n D ∧ V n T D ≠ ⊤) ∧
    1 ≤ gamma n D ∧ gamma n D ≠ ⊤ ∧
    (∀ K : Policy n, peak D K = ⨆ T, through D K T) ∧
    (D = 0 → gamma n D = 1 ∧ peak D (fun _ : List (Vec n) => 0) = 1)

/-- Scalar convention, including zero uncertainty. -/
def Claim.scalar : Prop :=
  ∀ D : ℝ, 0 ≤ D → gamma 1 D = ENNReal.ofReal (1+D) ∧
    peak D (functional 1 D) = gamma 1 D ∧ peak D (coefficient 1 D) = gamma 1 D

-- part Determinants
/-- H₀ is the empty determinant. Positive orders use the entire cube. -/
def H (k : ℕ) : ℝ :=
  if k = 0 then 1 else sSup {v | ∃ A : Plant k, fits (prior k 1) A ∧ v = |A.det|}

/-- Determinant polynomial of degree n in (1.8). -/
def poly (n : ℕ) (D : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * H (k+1) * H k * D^k

/-- The coefficient c(D), with the larger value at D = 1. -/
def lowerExtra (D : ℝ) : ℝ := if 1 ≤ D then 2 else 1

-- part Leading
/-- Number of transitions in the comparison theorem. -/
def horizon (n : ℕ) := n*(n+1)+3
/-- K in the large-radius comparison. -/
def factor (n : ℕ) := 4 * H (n+1) * H n

/-- Both normalizations are by the radius variable, tending through real numbers.
Finiteness is explicit even though toReal has a default at infinity. -/
def common (n : ℕ) (c : ℝ) : Prop :=
  (∀ D : ℝ, 0 ≤ D → gamma n D ≠ ⊤ ∧ V n (horizon n) D ≠ ⊤) ∧
  Tendsto (fun D : ℝ => (gamma n D).toReal / D^n) atTop (𝓝 c) ∧
  Tendsto (fun D : ℝ => (V n (horizon n) D).toReal / D^n) atTop (𝓝 c)

-- part FixedTargets
/-- Theorem 1.3, (1.8). The lower bound is already through x_(n+1). -/
def Claim.fixedBounds : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ D : ℝ, 0 ≤ D →
    ENNReal.ofReal (1 + n * D^n + lowerExtra D * D^(n-1)) ≤ V n (n+1) D ∧
    V n (n+1) D ≤ gamma n D ∧ gamma n D ≤ peak D (functional n D) ∧
    peak D (functional n D) ≤ ENNReal.ofReal (poly n D) ∧
    peak D (recent n D) ≤ ENNReal.ofReal (poly n D)

/-- Theorem 1.3, (1.9), including the three low-dimensional conclusions. -/
def Claim.fixedLimits : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∃ c : ℝ, common n c ∧ IsAlgebraic ℚ c ∧
    (n : ℝ) ≤ c ∧ c ≤ H (n+1) / 2) ∧
  common 2 2 ∧ common 3 8 ∧ ∃ c : ℝ, common 4 c ∧ 16 ≤ c ∧ c ≤ 24

/-- Fixed-dimensional order for the minimax peak and functional midpoint. -/
def Claim.fixedOrder : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ D : ℝ in atTop,
    ENNReal.ofReal (b * D^n) ≤ gamma n D ∧
    gamma n D ≤ peak D (functional n D) ∧
    peak D (functional n D) ≤ ENNReal.ofReal (B * D^n)

-- part JointRatio
/-- Closed two-sided comparison with the same constants b and B. -/
def within (b B y r : ℝ) : Prop := b*r ≤ y ∧ y ≤ B*r

-- part Joint
/-- Theorem 6.2, (6.5) and (6.6). The same two constants work in all regimes.
The three implications impose both formulas at their common endpoints. -/
def Claim.joint : Prop :=
  ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D →
    let a := (n : ℝ) * D
    let s := Real.sqrt n
    let g := (gamma n D).toReal
    let l := Real.log g
    gamma n D ≠ ⊤ ∧ 1 ≤ g ∧
    (0 ≤ a ∧ a ≤ 1 → within b B l a) ∧
    (1 ≤ a ∧ a ≤ s → within b B l (a^2)) ∧
    (s ≤ a → within b B l (n * (1 + Real.log (a / s)))) ∧
    (Real.sqrt (Real.exp 1 * n) ≤ a →
      1 + Real.exp (-3 * (n : ℝ)) * Real.sqrt n.factorial * D^n ≤ g ∧
      g ≤ s * ((n : ℝ)+1)^2 * (s*D)^n)

-- part Effective
/-- Ascending integer coefficients and an open isolating interval with
integer endpoints divided by the same positive denominator. -/
abbrev RootCode := List ℤ × ℤ × ℤ × ℕ

/-- Evaluate an integer polynomial, constant coefficient first. -/
def horner (cs : List ℤ) (x : ℝ) :=
  cs.foldr (fun z v => (z : ℝ) + x*v) 0

/-- The code isolates c as the only real root in its interval of a nonzero polynomial. -/
def specifies (p : RootCode) (c : ℝ) : Prop :=
  let d := (p.2.2.2 : ℝ) + 1
  let I := Set.Ioo ((p.2.1 : ℝ) / d) ((p.2.2.1 : ℝ) / d)
  (∃ x, horner p.1 x ≠ 0) ∧ c ∈ I ∧ horner p.1 c = 0 ∧
  ∀ z ∈ I, horner p.1 z = 0 → z = c

-- part HorizonTargets
/-- Theorem 7.2, (7.4). The radius cutoff depends only on n. The equality
clause asks for some optimal finite policy with the stated initial action. -/
def Claim.horizonComparison : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ D : ℝ, d₀ ≤ D →
    let N := horizon n
    let ρ := 1 + factor n / D
    V n N D ≤ gamma n D ∧
    gamma n D ≤ ENNReal.ofReal ρ * V n N D ∧
    gamma n D ≠ ⊤ ∧
    ((∃ K : Policy n, through D K N = V n N D ∧ (‖K [0]‖ ≤ 1 ∨ ρ ≤ ‖K [0]‖)) →
      gamma n D = V n N D)

/-- Theorem 7.2, (7.5). A single total algorithm returns an exact algebraic
specification for each dimension. There is no hypothesis about a first action. -/
def Claim.effectiveLimit : Prop :=
  ∃ compute : ℕ → RootCode, Computable compute ∧
    ∀ n : ℕ, 2 ≤ n → ∃ c : ℝ,
      common n c ∧ IsAlgebraic ℚ c ∧ specifies (compute n) c

-- part Bellman
/-- Observation y is chosen after the action. There is no action constraint. -/
def worst (k : ℕ) (F : Rows n) (x u : Vec n) : ℝ≥0∞ :=
  ⨆ y : observations F x, value (update F x y.val) (u + y.val) k

/-- First moves of actual policies satisfying the all-time cap. -/
def feasibleFirst (F : Rows n) (x : Vec n) (L : ℝ) : Set (Vec n) :=
  {u | ∃ K : Policy n, K [x] = u ∧ allCost F x K ≤ ENNReal.ofReal L}

/-- Intersection over every finite successor constraint in (7.2). -/
def safeFirst (F : Rows n) (x : Vec n) (L : ℝ) : Set (Vec n) :=
  ⋂ k : ℕ, {u | worst k F x u ≤ ENNReal.ofReal L}

/-- Least member in increasing coordinate order. -/
def lexFirst (S : Set (Vec n)) (u : Vec n) : Prop :=
  u ∈ S ∧ ∀ v ∈ S, u = v ∨ ∃ i, u i < v i ∧ ∀ j, j < i → u j = v j

/-- Same selector at all times. Past controls are reconstructed from the starting F. -/
def stationary (σ : Rows n → Vec n → Vec n) (F : Rows n) : Policy n :=
  fromRule fun o x => σ (posterior F o) x

/-- Hausdorff convergence separately for each nonempty compact row. -/
def rowLimit (Fseq : ℕ → Rows n) (F : Rows n) : Prop :=
  ∀ i, Tendsto (fun j => Metric.hausdorffDist (Fseq j i) (F i)) atTop (𝓝 0)

-- part BellmanTargets
/-- Theorem 7.1, information states and the attained extrema in (7.1). -/
def Claim.bellman : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F → ∀ x : Vec n,
    (observations F x).Nonempty ∧ IsCompact (observations F x) ∧
    (∀ y, y ∈ observations F x ↔
      ∃ (A : Plant n) (w : Vec n), fits F A ∧ ‖w‖ ≤ 1 ∧ y = A *ᵥ x + w) ∧
    (∀ y ∈ observations F x, good D (update F x y)) ∧
    value F x 0 = ENNReal.ofReal ‖x‖ ∧
    ∀ k : ℕ,
      value F x (k+1) = max (ENNReal.ofReal ‖x‖) (⨅ u, worst k F x u) ∧
      (∃ u, worst k F x u = ⨅ v, worst k F x v) ∧
      (∀ u, worst k F x u ≠ ⊤ ∧
        ∃ y ∈ observations F x, worst k F x u = value (update F x y) (u+y) k) ∧
      value F x k ≠ ⊤ ∧ (∃ K, cost F x K k = value F x k)

/-- Sequential continuity on the product of compact-row hyperspaces and state space.
No continuity of the posterior update is asserted. -/
def Claim.continuity : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F →
  ∀ (x u : Vec n) (Fs : ℕ → Rows n) (xs us : ℕ → Vec n),
  (∀ j, good D (Fs j)) → rowLimit Fs F → Tendsto xs atTop (𝓝 x) →
  Tendsto us atTop (𝓝 u) → ∀ k : ℕ,
    Tendsto (fun j => (value (Fs j) (xs j) k).toReal) atTop (𝓝 (value F x k).toReal) ∧
    Tendsto (fun j => (worst k (Fs j) (xs j) (us j)).toReal)
      atTop (𝓝 (worst k F x u).toReal)

/-- Theorem 7.1, monotonicity and convergence to the actual all-time game. -/
def Claim.increase : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F → ∀ x : Vec n,
    Monotone (value F x) ∧
    (∀ G : Rows n, good D G → (∀ i, F i ⊆ G i) →
      ∀ k, value F x k ≤ value G x k) ∧
    allValue F x ≠ ⊤ ∧
    (⨆ k, value F x k) = allValue F x ∧
    Tendsto (fun k => (value F x k).toReal) atTop (𝓝 (allValue F x).toReal)

/-- Theorem 7.1, exact set of extendible moves at every admissible real level. -/
def Claim.actions : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F → ∀ x : Vec n,
  ∀ L : ℝ, (allValue F x).toReal ≤ L →
    feasibleFirst F x L = safeFirst F x L ∧
    (safeFirst F x L).Nonempty ∧ IsCompact (safeFirst F x L)

/-- One stationary selector works from every permitted information state.
The policy attains the infimum over unrestricted history laws. -/
def Claim.selector : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D →
    ∃ σ : Rows n → Vec n → Vec n,
      (∀ (F : Rows n), good D F → ∀ x : Vec n,
        lexFirst (safeFirst F x (allValue F x).toReal) (σ F x) ∧
        allCost F x (stationary σ F) = allValue F x ∧
        ∀ y ∈ observations F x, allValue (update F x y) (σ F x + y) ≤ allValue F x) ∧
      peak D (stationary σ (prior n D)) = gamma n D

-- part FiniteFormula
/-- Finite alternation in (7.7). Observations are tested against one matrix at the
leaf only. An infeasible branch imposes no bound. -/
def game (D L : ℝ) (n : ℕ) :
    ℕ → Vec n → List (Observation n) → List (Vec n) → Prop
  | 0, _, o, xs => ∀ A : Plant n, fits (posterior (prior n D) o) A →
      ∀ z ∈ xs, ‖z‖ ≤ L
  | t+1, x, o, xs => ∃ u : Vec n, ∀ z : Vec n,
      game D L n t z (o ++ [⟨x, z-u⟩]) (xs ++ [z])

/-- Integer polynomial in two variables as a list of coefficient/exponent triples. -/
abbrev Bivariate := List (ℤ × ℕ × ℕ)
/-- Disjunctive normal form with a sign tag on each integer polynomial. -/
abbrev SignFormula := List (List (Bool × Bivariate))

/-- Value of a bivariate polynomial at x and y. -/
def evaluate (p : Bivariate) (x y : ℝ) : ℝ :=
  (p.map fun a => (a.1 : ℝ) * x^a.2.1 * y^a.2.2).sum

/-- Finite disjunction of conjunctions. True tags mean nonnegative,
false tags mean strictly negative. Rational denominators can be cleared. -/
def holds (f : SignFormula) (x y : ℝ) : Prop :=
  ∃ clause ∈ f, ∀ p ∈ clause, (p.1 = true ↔ 0 ≤ evaluate p.2 x y)

-- part FormulaTargets
/-- The weak comparison uses finite attainment. All real next states are quantified. -/
def Claim.quantifiers : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (T : ℕ) (D L : ℝ), 0 ≤ D → 0 ≤ L →
    (V n T D ≤ ENNReal.ofReal L ↔ game D L n T 0 [] [])

/-- Effective elimination obligation for the finite epigraph and its normalized graph. -/
def Claim.eliminate : Prop :=
  ∃ E G : (ℕ × ℕ) → SignFormula, Computable E ∧ Computable G ∧
    ∀ n : ℕ, 1 ≤ n → ∀ (T : ℕ) (D L : ℝ),
      (holds (E (n,T)) D L ↔ 0 ≤ D ∧ 0 ≤ L ∧ game D L n T 0 [] []) ∧
      (holds (G (n,T)) D L ↔ 0 < D ∧ V n T D ≠ ⊤ ∧ L = (V n T D).toReal / D^n)

/-- The proof only needs eventual constancy of each rational-level test at infinity. -/
def Claim.tameLevels : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let f := fun D : ℝ => (V n (horizon n) D).toReal / D^n
    (∃ B : ℝ, ∀ D : ℝ, 1 ≤ D → |f D| ≤ B) ∧
    ∀ q : ℚ, (∀ᶠ D in atTop, (q : ℝ) ≤ f D) ∨ (∀ᶠ D in atTop, f D < (q : ℝ))

/-- Finite part of the limit, with effective isolation before transferring to γ. -/
def Claim.finiteLeading : Prop :=
  ∃ compute : ℕ → RootCode, Computable compute ∧
    ∀ n : ℕ, 2 ≤ n → ∃ c : ℝ,
      Tendsto (fun D : ℝ => (V n (horizon n) D).toReal / D^n) atTop (𝓝 c) ∧
      IsAlgebraic ℚ c ∧ specifies (compute n) c

-- part Plane
/-- State or coefficient row in the plane. -/
abbrev Point := Vec 2
/-- Optimal planar peak as a real polynomial in D. -/
def P (D : ℝ) := 1 + 2*D + 2*D^2
/-- Worst planar peak of functional centering. -/
def passivePeak (D : ℝ) := 1 + 2*D + 3*D^2

/-- Polynomial defining the transition for coefficient centering. -/
def cubic (d : ℝ) := 2*d^3 - d^2 - d - 1
/-- Infimum of the positive roots, with existence and uniqueness required separately. -/
def threshold := sInf {d : ℝ | 0 < d ∧ cubic d = 0}

-- part First
/-- Zero has its own clause. A signed scalar includes both rays of each axis. -/
def allowedFirst (D : ℝ) (u : Point) : Prop :=
  (D = 0 ∧ u = 0) ∨ (0 < D ∧ ∃ (i : Fin 2) (β : ℝ),
    u = β • axis i ∧ |β| ≤ min (2*D) (max (1-2*D) 0 / (3*D)))

-- part PlaneTargets
/-- Theorem 1.2, exact unrestricted value, attainment and both named laws.
The storage and one-correction assertions have separate, concrete witnesses. -/
def Claim.plane : Prop :=
  0 < threshold ∧ cubic threshold = 0 ∧
  (∀ d : ℝ, 0 < d → cubic d = 0 → d = threshold) ∧
  ∀ D : ℝ, 0 ≤ D →
    V 2 3 D = ENNReal.ofReal (P D) ∧ gamma 2 D = ENNReal.ofReal (P D) ∧
    (∃ K : Policy 2, K [0] = 0 ∧ through D K 3 = V 2 3 D ∧ peak D K = gamma 2 D) ∧
    peak D (functional 2 D) = ENNReal.ofReal (passivePeak D) ∧
    (peak D (coefficient 2 D) = ENNReal.ofReal (P D) ↔ D ≤ threshold) ∧
    (threshold < D → ENNReal.ofReal (P D) < peak D (coefficient 2 D))

/-- Theorem 1.2, both implications at each horizon, including D = 0. -/
def Claim.firstActions : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∀ u : Point,
    ((∃ K : Policy 2, K [0] = u ∧ through D K 3 = V 2 3 D) ↔ allowedFirst D u) ∧
    ((∃ K : Policy 2, K [0] = u ∧ peak D K = gamma 2 D) ↔ allowedFirst D u)

/-- Proposition 2.1. For every policy a fixed plant and an admissible disturbance
force the lower bound, strictly for a forbidden first move. -/
def Claim.planeAttack : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∀ K : Policy 2,
    ∃ (A : Plant 2) (w : Noise 2) (t : ℕ), fits (prior 2 D) A ∧ legal w ∧ t ≤ 3 ∧
      P D ≤ ‖state K A w 0 t‖ ∧
      (¬ allowedFirst D (K [0]) → P D < ‖state K A w 0 t‖)

/-- Proposition 4.3. Only the initial action is overridden. -/
def Claim.start : Prop :=
  ∀ D : ℝ, 0 < D → D < 1/2 → ∀ u : Point, allowedFirst D u →
    let K : Policy 2 := fromRule fun o x =>
      if o = [] then u else onRows (posterior (prior 2 D) o) coefficients x
    through D K 3 = ENNReal.ofReal (P D) ∧ peak D K = ENNReal.ofReal (P D)

-- part Signs
/-- Signed unit, with value one at zero. -/
def sign (x : ℝ) : ℝ := if x < 0 then -1 else 1

/-- Complementary planar coordinate. -/
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

-- part Correction
/-- One pair of coordinate radii per row. -/
abbrev Radii := Fin 2 → Point

/-- Coefficient half-widths divided by D for the positive-radius correction tests. -/
def widths (D : ℝ) (F : Rows 2) : Radii :=
  fun i j => rad (evals (F i) (axis j)) / D

/-- Geometric and width conditions (4.10), before either remaining test. -/
def oriented (D : ℝ) (prev z : Point) (now : Radii) (i : Fin 2) : Prop :=
  let j := other i
  let m' := D * prev i
  let n' := D * prev j
  let m := |m'|
  let b := |n'|
  let s := |z i|
  let t := |z j|
  0 < z i*z j*m'*n' ∧ s ≤ 7/5 ∧ 3 ≤ t ∧ t ≤ 4 ∧ b*s ≤ m*t ∧
  max (now j j) (now j i) ≤ 4/25

/-- (4.10)–(4.12). The product test makes both divisions legitimate.
The last inequality is tested on the entire closed real interval. -/
def trigger (D : ℝ) (prev z : Point) (old now : Radii) (i : Fin 2) : Prop :=
  let j := other i
  let m := |D * prev i|
  let b := |D * prev j|
  let s := |z i|
  let t := |z j|
  oriented D prev z now i ∧
  (let J := 1/5 + (1 + old i i*m + old i j*b - s)*t/(2*b)
   J ≤ 2233/500 ∧
   ∀ c ∈ Set.Icc (0 : ℝ) 1, c*(203/250 + J + 53/100*s - c*m*t/b) ≤ 7/2)

/-- Signed quantity subtracted from the indicated component on a trigger. -/
def shift (D : ℝ) (prev z : Point) (i : Fin 2) :=
  D * sign (z i * z (other i) * (D * prev (other i))) / 5

-- part FireHistory
/-- Last completed regressor, padded by zero initially. -/
def previous (o : List (Observation 2)) : Point :=
  (o.getLast?.map Observation.regressor).getD 0

/-- Strict threshold test together with the trigger in row i. -/
def fires (D : ℝ) (o : List (Observation 2)) (z : Point) (i : Fin 2) : Prop :=
  threshold < D ∧ trigger D (previous o) z
    (widths D (posterior (prior 2 D) o.dropLast))
    (widths D (posterior (prior 2 D) o)) i

/-- Some earlier state passed a trigger using just its available records. -/
def already (D : ℝ) (o : List (Observation 2)) : Prop :=
  ∃ j : Fin o.length, ∃ i, fires D (o.take j.val) (o.get j).regressor i

/-- Construction 4.4 with full posterior and history-dependent stopping time. -/
def corrected (D : ℝ) : Policy 2 :=
  fromRule fun o z =>
    let F := posterior (prior 2 D) o
    if populated F then fun i => coefficients F z i -
      if ¬ already D o ∧ fires D o z i then shift D (previous o) z i else 0
    else 0

/-- Time and component pairs where the actual command differs from coefficient centering. -/
def differences (D : ℝ) (K : Policy 2) (A : Plant 2) (w : Noise 2) : Set (ℕ × Fin 2) :=
  {p | let h := path K A w 0 p.1
       K h p.2 ≠ coefficients (rowsAt (prior 2 D) K h) (lastState h) p.2}

-- part CorrectionTargets
/-- Theorem 1.2. Count (time, component) pairs along each path against
coefficient centering in the row sets of the actual corrected policy. -/
def Claim.oneCorrection : Prop :=
  ∀ D : ℝ, threshold < D → D ≤ 4/3 →
    let K := corrected D
    K [0] = 0 ∧ peak D K = gamma 2 D ∧ peak D K = ENNReal.ofReal (P D) ∧
    ∀ (A : Plant 2) (w : Noise 2), fits (prior 2 D) A → legal w →
      (differences D K A w).Subsingleton ∧
      ∀ (t : ℕ) (i : Fin 2),
        let h := path K A w 0 t
        let o := past K h
        let z := lastState h
        let F := rowsAt (prior 2 D) K h
        fits F A ∧
        K h i = coefficients F z i -
          if ¬ already D o ∧ fires D o z i then shift D (previous o) z i else 0

-- part Store
/-- Strip on the row parameter. The zero strip 0 ≤ a·0 ≤ 0 is padding. -/
structure Strip where
  normal : Point
  lo : ℝ
  hi : ℝ

/-- Padding strip that imposes no constraint. -/
def blank : Strip := ⟨0,0,0⟩
/-- Unit strip from the scalar residual y at regressor x. -/
def seen (x : Point) (y : ℝ) : Strip := ⟨x, y-1, y+1⟩

/-- Membership in the two closed half-planes defining a strip. -/
def inside (s : Strip) (a : Point) : Prop :=
  s.lo ≤ dotProduct a s.normal ∧ dotProduct a s.normal ≤ s.hi

/-- Four coordinate half-planes, then three strips, newest first. -/
structure File where
  lo : Point
  hi : Point
  first : Strip
  second : Strip
  third : Strip

/-- Intersection of the coordinate box and the three stored strips. -/
def readFile (f : File) : Set Point :=
  {a | (∀ i, f.lo i ≤ a i ∧ a i ≤ f.hi i) ∧
    inside f.first a ∧ inside f.second a ∧ inside f.third a}

/-- Exactly one file for each planar row. -/
abbrev Files := Fin 2 → File
/-- Row sets described by the files. -/
def readRows (f : Files) : Rows 2 := fun i => readFile (f i)

/-- Prior coordinate bounds with all three slots empty. -/
def initialFiles (D : ℝ) : Files :=
  fun _ => ⟨fun _ => -D, fun _ => D, blank, blank, blank⟩

/-- Finite controller mode, including a flag for the one permitted correction. -/
inductive Phase
  | waiting | delayed | centering | correctedOnce
  deriving DecidableEq

/-- Memory immediately after issuing u at z. Besides the two files, there are
eight real numbers and a four-valued phase. Only a delayed switch uses G. -/
structure Memory where
  files : Files
  z : Point
  u : Point
  G : Fin 2 → Point
  phase : Phase

/-- Restart at z with zero action and no inherited observations. -/
def fresh (D : ℝ) (z : Point) : Memory := ⟨initialFiles D, z, 0, 0, .waiting⟩
/-- Issue the functional midpoint command using the stored row sets. -/
def centering (f : Files) (z : Point) : Memory :=
  ⟨f, z, onRows (readRows f) predict z, 0, .centering⟩

/-- (5.16) intersects the earlier prediction with the actual observation.
The fourth strip is discarded, even on an infinite segment. -/
def recordStep (m : Memory) (v : Point) : Memory :=
  let next : Files := fun i =>
    let f := m.files i
    let y := v i - m.u i
    let I := evals (readFile f) m.z
    let s : Strip := ⟨m.z, max (sInf I) (y-1), min (sSup I) (y+1)⟩
    ⟨f.lo, f.hi, s, f.first, f.second⟩
  centering next v

/-- Update the stored data after observing the next state. -/
abbrev Step := Memory → Point → Memory

/-- All plays start at zero. The initial command is zero. Only the accumulator
survives between calls. The list implements the interface to unrestricted laws. -/
def memory (D : ℝ) (step : Step) (h : List Point) :=
  (h.drop 1).foldl step (fresh D 0)

/-- Action output by the controller after processing the current history. -/
def online (D : ℝ) (step : Step) : Policy 2 := fun h => (memory D step h).u

/-- On every possible path the two files always retain the true plant. -/
def retained (D : ℝ) (step : Step) : Prop :=
  ∀ (A : Plant 2) (w : Noise 2), fits (prior 2 D) A → legal w → ∀ t,
    let m := memory D step (path (online D step) A w 0 t)
    fits (readRows m.files) A

-- part SmallStore
/-- Proposition 5.9 before and after a correction. Only the previous file, its
coordinate bounds, and the newest observation enter the next file. -/
def beforeSmall (m : Memory) (v : Point) : Files := fun i =>
    let S := readFile (m.files i)
    ⟨fun j => sInf (evals S (axis j)), fun j => sSup (evals S (axis j)),
      seen m.z (v i - m.u i), (m.files i).first, blank⟩

/-- Update the coordinate boxes and apply the first permitted correction. -/
def smallStep (D : ℝ) (m : Memory) (v : Point) : Memory :=
  let f := beforeSmall m v
  let act := onRows (readRows f) coefficients v
  let test := fun i => threshold < D ∧ m.phase ≠ .correctedOnce ∧
    trigger D m.z v (widths D (readRows m.files)) (widths D (readRows f)) i
  let u := fun i => act i - if test i then shift D m.z v i else 0
  ⟨f, v, u, 0, if ∃ i, test i then .correctedOnce else m.phase⟩

-- part PlaneTools
/-- Normalized one-observation rows in (5.1). -/
def single (Z v : Point) : Rows 2 := update (prior 2 1) Z v
/-- Sum of absolute planar components. -/
def oneNorm (v : Point) : ℝ := |v 0| + |v 1|

-- part SwitchTests
/-- Difference of the two regressor magnitudes in absolute value. -/
def balance (Z : Point) : ℝ := abs (|Z 0| - |Z 1|)
/-- First coordinate attaining the maximum magnitude. -/
def dominant (Z : Point) : Fin 2 := if |Z 1| ≤ |Z 0| then 0 else 1
/-- Saturation to the closed unit interval about zero. -/
def clip (v : ℝ) := max (-1) (min 1 v)

/-- Disjunction of the three conditions for one more zero command in (5.3). -/
def waitTest (D : ℝ) (Z v : Point) : Prop :=
  ‖v‖ ≤ 1 + (1/D)/2 ∨ oneNorm v ≤ 2 ∨ (‖Z‖ ≤ 1 ∧ oneNorm v ≤ 2+2*D)

/-- Disjunction of the two immediate-switch conditions (5.4) and (5.5). -/
def nowTest (D : ℝ) (Z v : Point) : Prop :=
  2+2*D < oneNorm v ∨ (2 < ‖Z‖ ∧ balance Z < 1 ∧ ‖v‖ ≤ oneNorm Z - 1)

/-- Construction 5.2. The first coordinate wins ties. -/
def gain (Z v : Point) : ℝ :=
  let j := dominant Z
  let δ := balance Z
  if 1 < ‖Z‖ ∧ 1 ≤ δ then clip (v j / Z j)
  else if 1 < ‖Z‖ ∧ ‖Z‖ ≤ 2 ∧ δ < 1 ∧ 0 < (v 0 / Z 0) * (v 1 / Z 1)
  then clip (v j / Z j * max (1 - (1-δ)/min |v 0| |v 1|) 0)
  else 0

/-- Matrix G shifting the normalized row boxes after a scalar action. -/
def translation (Z v : Point) : Fin 2 → Point :=
  let j := dominant Z
  let l := gain Z v
  if l = 0 then 0 else fun i k => if k = j then l * v i / v j else 0

-- part SwitchStore
/-- During the wait keep just the two most recent completed transitions. -/
def lastTwo (D : ℝ) (m : Memory) (v : Point) : Files := fun i =>
  ⟨fun _ => -D, fun _ => D, seen m.z (v i - m.u i), (m.files i).first, blank⟩

/-- The translated one-strip option is D(Gᵢ+Bᵢ). Its observation is vᵢ-uᵢ,
since D Gᵢ z = -uᵢ after a delay. Immediate selection forces both rows. -/
def selectFiles (D : ℝ) (m : Memory) (v : Point) (force : Bool) : Files := fun i =>
  if force = true ∨ rad (evals (single (D • m.z) v i) v) ≤ 2+2*D then
    ⟨fun j => D*(m.G i j-1), fun j => D*(m.G i j+1),
      seen m.z (v i - m.u i), blank, blank⟩
  else lastTwo D m v i

/-- Construction 5.1 with the storage convention of Proposition 5.9. -/
def mediumStep (D : ℝ) (m : Memory) (v : Point) : Memory :=
  if m.phase = .centering then
    if ‖v‖ ≤ 1 then fresh D v else recordStep m v
  else if waitTest D (D • m.z) v then ⟨lastTwo D m v, v, 0, 0, .waiting⟩
  else centering (selectFiles D m v false) v

/-- Construction 5.2. A visit to the unit square also cancels a pending delay. -/
def largeStep (D : ℝ) (m : Memory) (v : Point) : Memory :=
  let Z := D • m.z
  if ‖v‖ ≤ 1 then fresh D v
  else if m.phase = .centering then recordStep m v
  else if m.phase = .delayed then centering (selectFiles D m v false) v
  else if nowTest D Z v then centering (selectFiles D m v true) v
  else ⟨lastTwo D m v, v, (-D * gain Z v) • v, translation Z v, .delayed⟩

-- part Bounded
/-- Use the coefficient rule at 4/3 and the large-radius rule at 2. -/
def boundedStep (D : ℝ) : Step :=
  if D ≤ 4/3 then smallStep D else if D < 2 then mediumStep D else largeStep D

-- part StoreTargets
/-- Theorem 1.2 and Proposition 5.9. The named online controller is the witness.
The last clause is the bounded-storage version of functional centering. -/
def Claim.storage : Prop :=
  ∀ D : ℝ, 0 ≤ D →
    let K := online D (boundedStep D)
    K [0] = 0 ∧ retained D (boundedStep D) ∧
    through D K 3 = V 2 3 D ∧ peak D K = gamma 2 D ∧
    peak D K = ENNReal.ofReal (P D) ∧
    retained D recordStep ∧ peak D (online D recordStep) = ENNReal.ofReal (passivePeak D)

/-- Both constructions on each shared endpoint, including the all-zero history. -/
def Claim.branches : Prop :=
  ∀ D : ℝ, 0 ≤ D →
    let works := fun r => retained D r ∧ peak D (online D r) = ENNReal.ofReal (P D)
    (D ≤ 4/3 → works (smallStep D)) ∧ (4/3 ≤ D ∧ D ≤ 2 → works (mediumStep D)) ∧
    (2 ≤ D → works (largeStep D))

-- part Window
/-- [pⱼ,Wⱼ Zⱼ] in (6.2). Column zero contains the discrepancy,
the other columns are normalized regressor evaluations. -/
def block (d x : ℕ → Vec n) (R : ℕ → ℝ) (j : ℕ) : Plant (n-j+1) :=
  Matrix.of fun i c =>
    if c.val = 0 then (if i.val = 0 then R (j+1) else 0) - dotProduct (d (j+i.val)) (x j)
    else dotProduct (d (j+i.val)) (x (j+c.val)) / R (j+c.val)

/-- Conditions on local witnesses sufficient for both window estimates. -/
def respects (D : ℝ) (d x : ℕ → Vec n) (R : ℕ → ℝ) : Prop :=
  (∀ i ≤ n, 0 < R (i+1) ∧ ‖d i‖ ≤ D ∧ |R (i+1) - dotProduct (d i) (x i)| ≤ 1) ∧
  (∀ i, 1 ≤ i → i ≤ n → ‖x i‖ ≤ R i) ∧
  ∀ i ≤ n, ∀ j < i, |dotProduct (d i) (x j)| ≤ 1

-- part DetTargets
/-- Cube extrema and sign attainment, including the empty case.
Doubling needs k positive. The three small orders are used in §8. -/
def Claim.maximal : Prop :=
  H 0 = 1 ∧ H 1 = 1 ∧ H 2 = 2 ∧ H 3 = 4 ∧ H 4 = 16 ∧ H 5 = 48 ∧
  ∀ k : ℕ,
    (∀ A : Plant k, fits (prior k 1) A → |A.det| ≤ H k) ∧
    (∃ A : Plant k, (∀ i j, |A i j| = 1) ∧ |A.det| = H k) ∧
    1 ≤ H k ∧ H k ≤ (Real.sqrt k)^k ∧
    (1 ≤ k → 2 * H k ≤ H (k+1))

/-- Lemma 6.1. Local x₀ need not be zero. -/
def Claim.window : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (d x : ℕ → Vec n) (R : ℕ → ℝ),
    (∀ i ≤ n, 0 < R (i+1)) →
    R (n+1) = ∑ j ∈ Finset.range (n+1), (block d x R j).det

/-- Cauchy–Binet term bounds, their sum, and (6.4) with an older regressor. -/
def Claim.windowBound : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ (d x : ℕ → Vec n) (R : ℕ → ℝ),
  respects D d x R →
    (∀ j ≤ n, let k := n-j
      |(block d x R j).det| ≤ (n.choose k : ℝ) * H (k+1) * H k * D^k) ∧
    R (n+1) ≤ poly n D ∧
    (∀ v : Vec n, v ≠ 0 → (∀ i ≤ n, |dotProduct (d i) v| ≤ 1) →
      |(block d x R 0).det| ≤ H (n+1) * H n * D^(n-1) / ‖v‖)

/-- Witnesses for (6.3), in both versions, with no constraint from future states. -/
def Claim.witnesses : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ K : Policy n,
  (K = functional n D ∨ K = recent n D) → ∀ (A : Plant n) (w : Noise n),
  fits (prior n D) A → legal w →
    let x := state K A w 0
    ∀ i, ∃ d : Vec n, ‖d‖ ≤ D ∧ dotProduct d (x i) = max 1 ‖x (i+1)‖ - 1 ∧
      ∀ j < i, (K = functional n D ∨ i-n ≤ j) → |dotProduct d (x j)| ≤ 1

-- part HighTargets
/-- §6.1 with the completing plant outside the entire trajectory. -/
def Claim.cofactors : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ K : Policy n,
    ∃ (A : Plant n) (w : Noise n), fits (prior n D) A ∧ legal w ∧
      1 + n * D^n + lowerExtra D * D^(n-1) ≤ ‖state K A w 0 (n+1)‖

/-- Proposition 8.1, with an actual policy for each large radius. -/
def Claim.augmented : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in atTop,
    ∃ K : Policy n, peak D K ≤ ENNReal.ofReal (H (n+1)/2 * D^n + C*D^(n-1))

/-- Propositions 8.5 and 8.6. The extra three-dimensional estimate alone
uses a bound on the first action. -/
def Claim.lowDimensions : Prop :=
  ∀ D : ℝ, 0 ≤ D →
    ENNReal.ofReal (1 + 8*D^3 + lowerExtra D*D^2 + D) ≤ V 3 4 D ∧
    (∀ K : Policy 3, ‖K [0]‖ ≤ 2 →
      ENNReal.ofReal (1 + 8*D^3 + 4*D^2 + 2*D) ≤ through D K 4) ∧
    ENNReal.ofReal (1 + D + D^2 + D^3 + 16*D^4) ≤ V 4 5 D

-- part HorizonTools
/-- The support condition (7.6), without choosing a maximizing vector. -/
def ready (D : ℝ) (x : ℕ → Vec n) (s : ℕ) : Prop :=
  ∀ d : Vec n, ‖d‖ ≤ D → (∀ j < s, |dotProduct d (x j)| ≤ 1) →
    |dotProduct d (x s)| ≤ D / (4 * (n : ℝ)^(n-1))

/-- Finite prefix followed by centering with the entire actual segment. -/
def switchAt (D : ℝ) (K : Policy n) (s : ℕ) : Policy n :=
  fromRule fun o z =>
    if o.length < s then K (o.map Observation.regressor ++ [z])
    else onRows (posterior (prior n D) o) predict z

-- part HorizonAux
/-- Step 1 of Theorem 7.2. Only a bounded prefix is needed. -/
def Claim.waitingTime : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ᶠ D : ℝ in atTop,
    ∀ x : ℕ → Vec n, (∀ j ≤ horizon n, ‖x j‖ ≤ 2 * poly n D) →
    ∀ t : ℕ, (t = 1 ∨ t = 2) → ∃ s, t < s ∧ s ≤ horizon n ∧ ready D x s

/-- Lemma 7.3. After the test the switch is permanent and uses undivided
observations and the unit noise bound, even after a scaled finite segment. -/
def Claim.stop : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ᶠ D : ℝ in atTop,
    ∀ (K : Policy n) (A : Plant n) (w : Noise n), fits (prior n D) A → legal w →
    let x := state K A w 0
    ∀ s, (∃ t < s, factor n / D ≤ ‖x t‖) → ready D x s →
      ∀ i, s < i → ‖state (switchAt D K s) A w 0 i‖ ≤ D^n

/-- Equality of values does not imply preservation of a given optimal prefix.
The example after (7.5) fixes the entire nine-step policy on its domain. -/
def Claim.nonextension : Prop :=
  ∀ D : ℝ, 2 ≤ D →
    ∃ K : Policy 2, K [0] = 0 ∧ through D K 9 = V 2 9 D ∧ V 2 9 D = gamma 2 D ∧
      ∀ K' : Policy 2, (∀ h : List Point, 1 ≤ h.length → h.length ≤ 9 → K' h = K h) →
        ENNReal.ofReal (1 + D * P D) ≤ through D K' 10 ∧ gamma 2 D < peak D K'

/-- Supporting quantitative approximation, Proposition H.1. -/
def Claim.reciprocals : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ m T : ℕ, 1 ≤ m → m^n ≤ T →
    (V n T D).toReal⁻¹ - 2*n*D/m ≤ (gamma n D).toReal⁻¹ ∧
    (gamma n D).toReal⁻¹ ≤ (V n T D).toReal⁻¹

-- part JointSupport
/-- Square of the Frobenius norm. -/
def sqFrob (A : Plant n) := ∑ i, ∑ j, (A i j)^2

/-- Matrix of minimum squared Frobenius norm in the product of the rows. -/
def projects (F : Rows n) (A : Plant n) : Prop :=
  fits F A ∧ ∀ B, fits F B → sqFrob A ≤ sqFrob B

/-- Choose a minimizer, using zero if none exists off the feasible domain. -/
def leastMatrix (F : Rows n) : Plant n :=
  if h : ∃ A, projects F A then Classical.choose h else 0

/-- Apply the negative prediction of the current minimum-norm matrix. -/
def leastEnergy (n : ℕ) (D : ℝ) : Policy n :=
  fromRule fun o x => -(leastMatrix (posterior (prior n D) o) *ᵥ x)

/-- Bound on a product of k distinct increments in Proposition 6.3. -/
def bTerm (a : ℝ) (k : ℕ) := if k = 0 then (1 : ℝ) else (a / Real.sqrt k)^k
/-- Weighted sum of the first n+1 product bounds. -/
def budget (n : ℕ) (a : ℝ) :=
  ∑ k ∈ Finset.range (n+1), (2*(k : ℝ)+1)*bTerm a k

-- part JointTargets
/-- Proposition 6.3, unique projection, squared increment budget (6.8) and (6.7). -/
def Claim.energy : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D →
    let a := (n : ℝ)*D
    let K := leastEnergy n D
    Summable (bTerm a) ∧
    peak D K ≤ ENNReal.ofReal (min (Real.sqrt n * budget n a)
      (min (1 + a * budget n a) (1 + a * ∑' k, bTerm a k))) ∧
    ∀ (A : Plant n) (w : Noise n), fits (prior n D) A → legal w →
      let F := fun t => rowsAt (prior n D) K (path K A w 0 t)
      let M := fun t => leastMatrix (F t)
      (∀ t, ∃! B, projects (F t) B) ∧
      (∀ T : ℕ, (∑ t ∈ Finset.range T, sqFrob (M (t+1) - M t)) ≤ sqFrob A) ∧
      sqFrob A ≤ a^2

/-- Proposition 6.4 and Lemma 6.5. Grouping scales D by floor(n/k). -/
def Claim.dimension : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D →
    ENNReal.ofReal (1 + Real.exp (-3*(n : ℝ))*Real.sqrt n.factorial*D^n) ≤ gamma n D ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n → gamma k (((n/k : ℕ) : ℝ)*D) ≤ gamma n D) ∧
    ENNReal.ofReal (1 + n*D) ≤ gamma n D ∧
    (∀ E, D ≤ E → gamma n D ≤ gamma n E)

-- part Tree
/-- A check must close a whole cell or send *both* children for checking.
No split at an endpoint, failed arithmetic or exhausted depth can certify a tree. -/
inductive Decision (α : Type)
  | close
  | fail
  | branch (left right : α)

/-- Depth-limited universal tree check. Only an accepted leaf succeeds at depth zero. -/
def verifyTree {α : Type} (step : α → Decision α) : ℕ → α → Bool
  | 0, c => match step c with
    | .close => true
    | _ => false
  | k+1, c => match step c with
    | .close => true
    | .fail => false
    | .branch l r => verifyTree step k l && verifyTree step k r

/-- One semantic point persists across contractions, unless it is already safe.
This definition never asserts that a check succeeds. -/
def conserves {α : Type} (step : α → Decision α) (bad : α → Prop) : Prop :=
  ∀ c, bad c → match step c with
    | .close => False
    | .fail => True
    | .branch l r => bad l ∨ bad r

/-- Expand at most b levels. Every remaining node carries the remaining absolute
depth allowance from the root. Unexpected failure is distinct from an empty list. -/
def frontier {α : Type} (step : α → Decision α) : ℕ → ℕ → α → Option (List (ℕ × α))
  | 0, k, c => some [(k,c)]
  | b+1, k, c => match step c with
    | .close => some []
    | .fail => none
    | .branch l r => match k with
      | 0 => none
      | t+1 => do
        let u ← frontier step b t l
        let v ← frontier step b t r
        return u ++ v

-- part Mesh
/-- Integer numerators. Outward division uses Euclidean division at positive divisors. -/
structure ZI where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq

/-- Ceiling of an integer quotient with positive divisor. -/
def roundUp (x d : ℤ) := -((-x) / d)
/-- Interval after changing sign. -/
def negI (x : ZI) : ZI := ⟨-x.hi,-x.lo⟩
/-- Absolute-value interval, including zero when the signs straddle zero. -/
def absI (x : ZI) : ZI := ⟨max 0 (max x.lo (-x.hi)), max (-x.lo) x.hi⟩
/-- Outward numerator interval for a difference. -/
def minusI (x y : ZI) : ZI := ⟨x.lo-y.hi, x.hi-y.lo⟩
/-- Orient an interval according to a positive-sign flag. -/
def signedI (pos : Bool) (x : ZI) := if pos then x else negI x
/-- Reduce the upper endpoint to at most c. -/
def capI (x : ZI) (c : ℤ) : ZI := ⟨x.lo,min x.hi c⟩
/-- Increase the lower endpoint to at least c. -/
def raiseI (x : ZI) (c : ℤ) : ZI := ⟨max x.lo c,x.hi⟩
/-- Test that a closed integer interval has ordered endpoints. -/
def ordered (x : ZI) : Bool := decide (x.lo ≤ x.hi)
/-- Numerators for the nonnegative unit interval at scale N. -/
def unitI (N : ℤ) : ZI := ⟨0,N⟩

/-- One interval of integer numerators per real coordinate. -/
abbrev Cell (n : ℕ) := Fin n → ZI
/-- The scaled real number lies between the two closed numerators. -/
def holdsI (N : ℤ) (i : ZI) (x : ℝ) : Prop :=
  (i.lo : ℝ) ≤ N*x ∧ N*x ≤ (i.hi : ℝ)
/-- Componentwise containment of a real point at scale N. -/
def inCell (N : ℤ) (c : Cell n) (x : Vec n) : Prop := ∀ i, holdsI N (c i) (x i)
/-- The second cell has ordered endpoints contained in the first. -/
def subcell (u c : Cell n) : Prop :=
  ∀ i, (u i).lo ≤ (c i).lo ∧ (c i).lo ≤ (c i).hi ∧ (c i).hi ≤ (u i).hi

/-- Least maximizing index in the prescribed coordinate order. -/
def pivotI (w : Fin (n+1) → ℤ) (c : Cell (n+1)) :=
  let width := fun i => w i * ((c i).hi - (c i).lo)
  (List.finRange (n+1)).foldl (fun i j => if width i < width j then j else i) 0

/-- Split at the integer floor midpoint with a common face, rejecting endpoint cuts. -/
def bisectI (w : Fin (n+1) → ℤ) (c : Cell (n+1)) : Decision (Cell (n+1)) :=
  let i := pivotI w c
  let m := ((c i).lo + (c i).hi) / 2
  if (c i).lo < m ∧ m < (c i).hi then
    .branch (Function.update c i ⟨(c i).lo,m⟩) (Function.update c i ⟨m,(c i).hi⟩)
  else .fail

-- part TreeTargets
/-- A kernel proof of this induction and of the relevant instance of conserves
is required even if the tree is recomputed exactly. -/
def Claim.treeSound : Prop :=
  ∀ (α : Type) (step : α → Decision α) (bad : α → Prop), conserves step bad →
    ∀ k c, verifyTree step k c = true → ¬bad c

/-- Exact decomposition for a future proof in shards. A shard starting halfway
down the tree does not get a new absolute depth allowance. -/
def Claim.sharding : Prop :=
  ∀ (α : Type) (step : α → Decision α) (b k : ℕ) (c : α),
    verifyTree step k c = true ↔ ∃ pending, frontier step b k c = some pending ∧
      ∀ a ∈ pending, verifyTree step a.1 a.2 = true

/-- Quotient enclosures include negative numerators and exact division. -/
def Claim.outward : Prop :=
  ∀ p d : ℤ, 0 < d →
    (p/d)*d ≤ p ∧ p < (p/d+1)*d ∧ (roundUp p d-1)*d < p ∧ p ≤ roundUp p d*d

/-- The children meet on the bisection face. They cover real points. -/
def Claim.integerSplit : Prop :=
  ∀ n : ℕ, ∀ (N : ℤ) (w : Fin (n+1) → ℤ) (c l r : Cell (n+1)), 0 < N →
  subcell c c → bisectI w c = .branch l r →
    subcell c l ∧ subcell c r ∧ ∀ x, inCell N c x ↔ inCell N l x ∨ inCell N r x

-- part ProjectionCuts
/-- Sign for bit k of a root number, with a zero bit meaning positive. -/
def posBit (j k : ℕ) : Bool := (j / 2^k) % 2 == 0

/-- A pair of nonnegative magnitudes and the sign of the second coordinate
after reversing the vector, if necessary, to make the first nonnegative. -/
structure Ray where
  x : ZI
  y : ZI
  pos : Bool
  deriving Repr, DecidableEq

/-- Enforce a lower bound on the larger magnitude where one coordinate is too small. -/
def minNormI (p : Ray) (m : ℤ) : Ray :=
  ⟨if p.y.hi < m then raiseI p.x m else p.x, if p.x.hi < m then raiseI p.y m else p.y, p.pos⟩

/-- Enforce a lower bound on the sum of two magnitudes. -/
def minSumI (p : Ray) (m : ℤ) : Ray :=
  ⟨raiseI p.x (m-p.y.hi), raiseI p.y (m-p.x.hi), p.pos⟩

/-- Test that both magnitude intervals are nonempty. -/
def rayOK (p : Ray) := ordered p.x && ordered p.y
/-- Narrow v using the absolute projection bound with magnitudes a, b, v, w. -/
def narrowI (N : ℤ) (v a w b : ZI) (pos : Bool) (r : ℤ) : ZI :=
  let t := if pos ∧ 0 < a.hi then raiseI v ((w.lo*b.lo-N*r)/a.hi) else v
  let k := if pos then w.hi*b.hi else -(w.lo*b.lo)
  if 0 < a.lo then capI t (roundUp (N*r+k) a.lo) else t

/-- Each of the four contractions sees all previous cuts. Empty means no strict
violation can survive this system of necessary inequalities. -/
def contractI (N : ℤ) (p : Ray) (a b : ZI) (r : ℤ) : Option (Ray × ZI × ZI) := do
  let x := narrowI N p.x a p.y b p.pos r
  guard (ordered x)
  let y := narrowI N p.y b x a p.pos r
  guard (ordered y)
  let c := narrowI N a x b y p.pos r
  guard (ordered c)
  let d := narrowI N b y c x p.pos r
  guard (ordered d)
  return (⟨x,y,p.pos⟩,c,d)

/-- Rounded range for an absolute projection with a known upper bound. -/
def projectionI (N : ℤ) (a b : ZI) (p : Ray) (limit : ℤ) : ZI :=
  let i : ZI := ⟨a.lo*p.x.lo,a.hi*p.x.hi⟩
  let j : ZI := ⟨b.lo*p.y.lo,b.hi*p.y.hi⟩
  let e := absI (minusI i (signedI p.pos j))
  ⟨e.lo/N, min limit (roundUp e.hi N)⟩

/-- Mixed products retain scale N². Terminal products are rounded to scale N
before the signed subtraction. All integer calculations use unbounded ℤ. -/
def crossI (divisor : ℤ) (v z : Ray) : ZI :=
  let times := fun i j : ZI => ZI.mk (i.lo*j.lo/divisor) (roundUp (i.hi*j.hi) divisor)
  minusI (signedI z.pos (times v.x z.y)) (signedI v.pos (times v.y z.x))

/-- (E.19). extra=N on the fine mixed grid and 1 on the later grid. -/
def tightenI (extra : ℤ) (v z : Ray) (a b : ZI) (r g : ℤ) (det : ZI) : ZI :=
  let cap := (absI det).hi
  let cap := if 0 < a.lo then min cap (roundUp (extra*(v.y.hi*g+z.y.hi*r)) a.lo) else cap
  let cap := if 0 < b.lo then min cap (roundUp (extra*(v.x.hi*g+z.x.hi*r)) b.lo) else cap
  ⟨max det.lo (-cap), min det.hi cap⟩

/-- Upper support from the box and each available coordinate elimination of a central slab. -/
def slabBound (N extra : ℤ) (v z : Ray) (det m A B : ℤ) : ℤ :=
  let boxMax := roundUp (A*v.x.hi+B*v.y.hi) N
  let c := if 0 < z.x.lo then min boxMax
    (roundUp (m*v.x.hi*extra+B*det) (extra*z.x.lo)) else boxMax
  if 0 < z.y.lo then min c (roundUp (m*v.y.hi*extra+A*det) (extra*z.y.lo)) else c

-- part MeasuredI
/-- One coordinate candidate for (E.1). When a denominator can vanish,
omit the upper cut and use a sign or box lower bound. In the terminal case
a denominator identically zero contributes no cut in either direction. -/
def axisCut (fine : Bool) (extra base : ℤ) (best x den c : ZI) (e other : ℤ) (det : ZI) : ZI :=
  let l := c.lo+e
  let h := c.hi+e
  let p := l*(if 0 ≤ l then x.lo else x.hi)*extra + other*det.lo
  let q := h*(if 0 ≤ h then x.hi else x.lo)*extra + other*det.hi
  if 0 < den.lo then
    ⟨min best.lo (p / (extra * if 0 ≤ p then den.hi else den.lo)),
     min best.hi (roundUp q (extra * if 0 ≤ q then den.lo else den.hi))⟩
  else if fine ∨ 0 < den.hi then ⟨min best.lo (if p < 0 then base else 0), best.hi⟩
  else best

/-- Two-sided enclosure of the signed support in (E.1) using both coordinate cuts. -/
def measuredI (fine : Bool) (N : ℤ) (v z : Ray) (det c : ZI) (A B e : ℤ) : ZI :=
  let unit := if fine then N else 1
  let init : ZI := ⟨(A*v.x.lo+B*v.y.lo)/N, roundUp (A*v.x.hi+B*v.y.hi) N⟩
  let base := if fine then -init.hi else -50*N
  let u := axisCut fine unit base init v.x z.x c e B det
  let t := axisCut fine unit base u v.y z.y (signedI (v.pos == z.pos) c) e A det
  ⟨max base t.lo, if fine then t.hi else max base t.hi⟩

/-- Bounds from the two signs of a single slab, ordered as R,S,B₁′,B₀
and the unrounded sum of the two upper numerators for the paired support. -/
structure BoundsI where
  r : ℤ
  s : ℤ
  half : ℤ
  bias : ℤ
  pairSum : ℤ
  deriving Repr

/-- Evaluate both slab orientations for the unpaired rows and the surviving pair. -/
def fromSlabI (fine : Bool) (N : ℤ) (v z : Ray) (det : ZI) (c d : ZI) (a b g : ℤ) : BoundsI :=
  let f := measuredI fine N v z det
  let pos := f c N N N
  let neg := f (negI c) N N N
  let u := (f c (N-a) (N-b) (N-g)).hi
  let l := (f (negI c) (N-a) (N-b) (N-g)).hi
  ⟨roundUp (pos.hi+neg.hi) 2,
   roundUp ((f d N N N).hi + (f (negI d) N N N).hi) 2,
   roundUp (max (u+neg.hi) (l+pos.hi)) 2,
   max (u + roundUp (neg.hi-pos.lo) 2) (l + roundUp (pos.hi-neg.lo) 2), u+l⟩

-- part MixedI
/-- Numerator scale of the mixed subdivision. -/
def mScale : ℤ := 1000000

/-- Four sign pairs per region, last sign changing fastest. -/
def mixRoot (i : Fin 12) : Cell 6 :=
  let z := unitI (if i.val / 4 = 2 then mScale else 6*mScale)
  let v := unitI (mScale+2*z.hi)
  ![z,z,v,v,unitI mScale,unitI mScale]

/-- Main mixed acceptance test or its alternate axial bound at positive lower b. -/
def mixPass (a b : ZI) (F G r q : ℤ) (g : ZI) : Bool :=
  let N := mScale
  let axial := if 0 < b.lo then
    let c := F-2*g.lo+roundUp (2*(N-b.lo)*(b.lo+g.hi)) b.lo
    decide (c*(if 0 ≤ c then a.hi else a.lo) ≤ (N-b.hi)*(q+2*(N-g.hi)))
    else false
  decide (a.hi*(F-r)+b.hi*G ≤ 2*N*N+q*(2*N-a.hi-b.hi)) || axial

/-- §E.4 for (E.4). None closes the cell. The unbisected reciprocal radius
always starts in [1/2,3/4]. Keep g,r from before the cut on V. -/
def mixContract (i : Fin 12) (c : Cell 6) : Option (Cell 6) := do
  let N := mScale
  let mode := i.val / 4
  let z : Ray := ⟨c 0,c 1,posBit i.val 1⟩
  let v : Ray := ⟨c 2,c 3,posBit i.val 0⟩
  let z := if mode = 2 then z else minNormI z N
  let v := if mode = 2 then minSumI v (14*N/3) else minSumI (minNormI v (5*N/4)) (2*N)
  guard (rayOK z && rayOK v)
  let q := if mode = 2 then max (N/2) (2*N*N/(v.x.hi+v.y.hi-2*N)) else N/2
  let (z,a,b) ← contractI N z (c 4) (c 5) N
  let (v,a,b) ← contractI N v a b (3*N/4)
  let g := projectionI N a b z N
  let r := projectionI N a b v (3*N/4)
  guard (g.lo ≤ N ∧ r.lo ≤ 3*N/4)
  let vmax := N + roundUp ((N-a.lo)*z.x.hi+(N-b.lo)*z.y.hi) N - g.lo
  let v : Ray := ⟨capI v.x vmax,capI v.y (N+z.x.hi+z.y.hi),v.pos⟩
  guard (rayOK v)
  let raw := tightenI N v z a b r.hi g.hi (crossI 1 v z)
  guard (ordered raw)
  let det := absI raw
  let B := fromSlabI true N v z det v.x v.y a.lo b.lo g.lo
  let G := slabBound N N v z det.hi N N N
  let R := min G B.r
  guard (mode ≠ 1 ∨ 14*N ≤ 3*R)
  let q := max q r.lo
  let q := if mode = 1 then max q (2*N*N/(R-2*N)) else q
  let F := min (R-r.lo) (slabBound N N v z det.hi (N-g.lo/2) (N-a.lo/2) (N-b.lo/2))
  let pass := fun f u => mixPass a b f u r.lo q g
  guard (!pass F G)
  let G := min G B.s
  guard (!pass F G)
  guard (0 ≤ B.pairSum)
  let F := min F B.half
  guard (!pass F G)
  guard (mode ≠ 0 ∨ pass (min F B.bias) G = false)
  return ![z.x,z.y,v.x,v.y,a,b]

/-- Close an excluded or verified cell, otherwise split the contracted six intervals. -/
def mixNode (i : Fin 12) (c : Cell 6) : Decision (Cell 6) :=
  match mixContract i c with
  | none => .close
  | some b => bisectI ![4,4,3,3,8,8] b

-- part MixedChecks
/-- All twelve signed roots. This is a proof obligation, not an evaluated report. -/
def Claim.mixTrees : Prop :=
  ∀ i : Fin 12, verifyTree (mixNode i) 120 (mixRoot i) = true

-- part TerminalI
/-- Numerator scale of the terminal subdivision. -/
def tScale : ℤ := 1048576

/-- Eight sign triples per domain, X changing fastest. Domain numbers start at zero. -/
def termRoot (i : Fin 32) : Cell 9 :=
  let N := tScale
  let d := i.val / 8
  let z := unitI (if d = 0 then N else if d = 2 then roundUp (12*N) 5 else 2*N)
  let q : ZI := if d = 3 then ⟨N/4,N/2⟩ else ⟨N/2,3*N/4⟩
  let v := unitI (N+2*z.hi)
  let x := unitI (2*v.hi+q.hi)
  ![z,z,v,v,x,x,unitI N,unitI N,q]

/-- Apply (E.14) only when the denominator sign and multiplier allow elimination. -/
def directedI (f : ℤ) (num den : ZI) (det cap low : ℤ) (pos : Bool) : ℤ :=
  let j := signedI (decide (0 ≤ den.hi)) den
  let m := signedI (!pos) (signedI (decide (0 ≤ den.hi)) num)
  if j.lo ≤ 0 ∨ m.lo < 0 then f else
    let s := det*cap - low*(if 0 ≤ low then m.lo else m.hi)
    max (-50*tScale) (min f (roundUp s (if 0 ≤ s then j.lo else j.hi)))

/-- Sequentially apply the two coordinate triples of (E.14). -/
def axesI (f : ℤ) (x v : Ray) (det A B low : ℤ) (pos : Bool) : ℤ :=
  let g := directedI f x.x v.x det B low pos
  directedI g (signedI (x.pos == v.pos) x.y) v.y det A low pos

/-- (E.15). The first directed term alone may use the fixed center p. -/
def olderI (x z : Ray) (det w g A B start : ℤ) (paired : Bool) : ℤ :=
  let u := x.x.hi + x.y.hi
  let p := if paired then roundUp (A*x.x.hi+B*x.y.hi) tScale else u
  let l := w-tScale+g
  let sum := fun s => axesI p x z det A B (l + if paired then g/2 else 0) s +
    axesI u x z det tScale tScale l (!s)
  min start (if paired then max (sum true) (sum false) else sum true)

/-- Truncate both magnitude intervals at the same upper bound. -/
def limitRay (v : Ray) (m : ℤ) : Ray := ⟨capI v.x m, capI v.y m, v.pos⟩

/-- Initial domain restrictions on Z, V and q. The third domain excludes zero Z. -/
def termStart (mode : ℕ) (z v : Ray) (q : ZI) : Option (Ray × Ray × ZI) := do
  let N := tScale
  if mode = 2 then
    let lo := max z.x.lo z.y.lo
    let hi := max z.x.hi z.y.hi
    guard (0 < hi)
    let q := if 0 < lo then raiseI q (2*N-roundUp (3*N*N) lo) else q
    let q := raiseI q (N*N/hi)
    guard (ordered q)
    let z := minNormI (limitRay z (roundUp (3*N*N) (2*N-q.hi))) (N*N/q.hi)
    let v := minNormI v N
    guard (rayOK z && rayOK v)
    return (z,v,q)
  else
    let bound := if mode = 1 then 2*N else 2*N+2*N*N/q.hi
    let z := if mode = 1 then minNormI (limitRay z (roundUp (N*N) q.lo)) N else z
    guard (rayOK z && decide (bound ≤ v.x.hi + v.y.hi))
    let lo := max z.x.lo z.y.lo
    let q := if mode = 1 then
        (if 0 < lo then capI q (roundUp (N*N) lo) else q)
      else raiseI q (2*N*N/(v.x.hi+v.y.hi-2*N))
    let v := minNormI (minSumI v bound) (N+q.lo/2)
    let q := capI q (2*(max v.x.hi v.y.hi-N))
    guard (rayOK v && ordered q)
    return (z,v,q)

/-- Close on impossible bounds or the rounded sufficient inequality for (E.7). -/
def termPass (a b : ZI) (q s F G : ℤ) : Bool :=
  let N := tScale
  decide (2*F < s ∨ G < 0 ∨ a.hi*(2*F-3*s)+2*b.hi*G ≤
    2*(q*(2*N*N+(2*N-a.hi-b.hi)*q)/N))

/-- Tighten only against a strict violation. Do not recompute supports at this node. -/
def reverseCuts (z v x : Ray) (a b q : ZI) (s F G q2 h m : ℤ) : Option (Cell 9) := do
  let N := tScale
  let ρ := q.lo*q.lo/N
  let C := 2*(q.lo+ρ)*N
  let f := F+ρ-3*s/2
  let l := G+ρ
  let a := if 0 < f then raiseI a ((C-b.hi*l)/f) else a
  let b := raiseI b ((C-a.hi*max 0 f)/l)
  let top := if 0 < a.lo then min q2
    (roundUp (2*(a.hi*(F+ρ)+b.hi*l-C)) (3*a.lo)) else q2
  guard (0 ≤ top)
  let (x,a,b) ← contractI N x a b top
  let (v,a,b) ← contractI N v a b h
  let (z,a,b) ← contractI N z a b m
  return ![z.x,z.y,v.x,v.y,x.x,x.y,a,b,q]

-- part TerminalPass
/-- §E.4 for (E.7). The lower bounds g,r,s are sampled at three distinct
points in the contraction. The interval vz is saved before truncating X. -/
def termContract (i : Fin 32) (c : Cell 9) : Option (Cell 9) := do
  let N := tScale
  let d := i.val / 8
  let (z,v,q) ← termStart d ⟨c 0,c 1,posBit i.val 2⟩ ⟨c 2,c 3,posBit i.val 1⟩ (c 8)
  let x := minNormI ⟨c 4,c 5,posBit i.val 0⟩ q.lo
  guard (rayOK x)
  let q2 := roundUp (q.hi*q.hi) N
  let (z,a,b) ← contractI N z (c 6) (c 7) N
  let (v,a,b) ← contractI N v a b q.hi
  let (x,a,b) ← contractI N x a b q2
  let A := N-a.lo/2
  let B := N-b.lo/2
  let g := (projectionI N a b z N).lo
  guard (g ≤ N)
  let top := N+z.x.hi+z.y.hi
  let bound := if d = 2 then N+roundUp (A*z.x.hi+B*z.y.hi) N-3*g/2
    else N+roundUp ((N-a.lo)*z.x.hi+(N-b.lo)*z.y.hi) N-g
  let v : Ray := ⟨capI v.x bound, capI v.y top,v.pos⟩
  guard (rayOK v)
  let m := min N (roundUp (top-v.x.lo) 2)
  let n₂ := min N (roundUp (top-v.y.lo) 2)
  let r := (projectionI N a b v q.hi).lo
  guard (g ≤ m ∧ 0 ≤ n₂ ∧ r ≤ q.hi)
  let vz := tightenI 1 v z a b q.hi m (crossI N v z)
  guard (ordered vz)
  let det := absI vz
  let mr := m-g/2
  let R := slabBound N 1 v z det.hi m N N
  let L := slabBound N 1 v z det.hi n₂ N N
  let P₀ := slabBound N 1 v z det.hi mr A B
  let one := fromSlabI false N v z det v.x v.y a.lo b.lo g
  guard (d = 2 ∨ 0 ≤ one.pairSum)
  let R := if d = 2 then olderI v z det.hi v.x.lo g N N R false else min R one.r
  let L := if d = 2 then olderI v z det.hi v.y.lo 0 N N L false else min L one.s
  let P₁ := if d = 2 then olderI v z det.hi v.x.lo g A B P₀ true else min P₀ one.half
  let xx := if d = 2 then x.x else capI x.x (q.hi-r+one.bias)
  let x : Ray := ⟨capI xx (min (P₁+q.hi-3*r/2) (R+q.hi-2*r)),capI x.y (L+q.hi),x.pos⟩
  guard (rayOK x)
  let h := min q.hi (roundUp (R+q.hi-x.x.lo) 2)
  let j := min q.hi (roundUp (L+q.hi-x.y.lo) 2)
  let s := (projectionI N a b x q2).lo
  guard (r ≤ h ∧ 0 ≤ j ∧ s ≤ q2)
  let xz := tightenI 1 x z a b q2 m (crossI N x z)
  let xv := tightenI 1 x v a b q2 h (crossI N x v)
  guard (ordered xz && ordered xv)
  let e := absI xz
  let y := (absI xv).hi
  let hr := h-r/2
  let p := slabBound N 1 x z e.hi mr A B
  let u := slabBound N 1 x z e.hi m N N
  let l := slabBound N 1 x z e.hi n₂ N N
  let F := min p (slabBound N 1 x v y hr A B)
  let G := min l (slabBound N 1 x v y j N N)
  let ok := termPass a b q.lo s
  guard (!ok F G)
  let two := fromSlabI false N x z e v.x v.y a.lo b.lo g
  let p := if d = 2 then olderI x z e.hi v.x.lo g A B p true else min p two.half
  let u := if d = 2 then olderI x z e.hi v.x.lo g N N u false else min u two.r
  let l := if d = 2 then olderI x z e.hi v.y.lo 0 N N l false else min l two.s
  let both := fun f h₀ m₀ => if 0 < det.lo then min f
    (roundUp (e.hi*h₀+y*m₀) det.lo) else f
  let F := both (min F p) hr mr
  let G := both (min G l) j n₂
  guard (!ok F G)
  let line := fun f cap c₁ c₂ low pos =>
    directedI (axesI f x v y c₁ c₂ low pos) xz vz y cap low pos
  let second := line l n₂ N N (x.y.lo-q.hi)
  let G := min G (second true + second false)
  guard (!ok F G)
  let first := fun pos => line p mr A B (x.x.lo-q.hi+3*r/2) pos +
    line u m N N (x.x.lo-q.hi+r) (!pos)
  let F := min F (max (first true) (first false))
  guard (!ok F G)
  reverseCuts z v x a b q s F G q2 h m

/-- Close or bisect the nine intervals after the reverse pass. -/
def termNode (i : Fin 32) (c : Cell 9) : Decision (Cell 9) :=
  match termContract i c with
  | none => .close
  | some b => bisectI ![3,3,5,5,5,5,6,6,12] b

-- part TerminalChecks
/-- All 32 signed roots, with one absolute depth limit per root. -/
def Claim.termTrees : Prop :=
  ∀ i : Fin 32, verifyTree (termNode i) 144 (termRoot i) = true

-- part Slab
/-- Signed determinant of two planar vectors. -/
def cross (v z : Point) := v 0*z 1 - v 1*z 0
/-- Coordinate rectangle intersected with a slab centered at C. -/
def sliced (z : Point) (C A B e : ℝ) : Set Point :=
  {f | |f 0| ≤ A ∧ |f 1| ≤ B ∧ |dotProduct f z-C| ≤ e}
/-- Upper support of the sliced rectangle in direction L, used for nonempty slices. -/
def supportAt (L z : Point) (C A B e : ℝ) :=
  sSup (evals (sliced z C A B e) L)

/-- Keep the current upper bound or improve it by eliminating coordinate i. -/
def axisSupport (L z : Point) (C e otherCap bound : ℝ) (i : Fin 2) : ℝ :=
  if z i = 0 then bound else min bound
    ((C * L i * sign (z i) + e * |L i| + otherCap * |cross L z|) / |z i|)

/-- Signed half-difference with components a and negative b. -/
def planePair (a b : ℝ) : Point := ![a,-b]
/-- The chosen orientation represents the vector up to an overall reversal. -/
def onRay (pos : Bool) (v : Point) : Prop :=
  let u : Point := ![|v 0|, if pos then |v 1| else -|v 1|]
  v = u ∨ v = -u

/-- Prediction radius in the unit square cut by the latest observation. -/
def measuredRad (L z : Point) (v : ℝ) :=
  (supportAt L z v 1 1 1 + supportAt L z (-v) 1 1 1)/2

/-- Bound B₁′ on half-separation from the fixed pair center in (E.3). -/
def halfBound (L z : Point) (v a b g : ℝ) : ℝ :=
  let u := fun c => supportAt L z c (1-a) (1-b) (1-g)
  let h := fun c => supportAt L z c 1 1 1
  max (u v + h (-v)) (u (-v) + h v) / 2

/-- Bound B₀ on the deviation from the midpoint of a single-observation prediction. -/
def biasBound (L z : Point) (v a b g : ℝ) : ℝ :=
  let u := fun c => supportAt L z c (1-a) (1-b) (1-g)
  let h := fun c => supportAt L z c 1 1 1
  max (u v + (h (-v)-h v)/2) (u (-v) + (h v-h (-v))/2)

-- part SlabTargets
/-- (E.1). The empty inner minimum leaves the box support unchanged. -/
def Claim.slab : Prop :=
  ∀ (L z : Point) (C A B e : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ e →
  (sliced z C A B e).Nonempty →
    let m := A*|L 0| + B*|L 1|
    IsGreatest (evals (sliced z C A B e) L)
      (axisSupport L z C e A (axisSupport L z C e B m 0) 1)

/-- (E.14), including signed multipliers, (E.18) and (E.19). -/
def Claim.eliminations : Prop :=
  ∀ (L v z f : Point) (A B m h low ε : ℝ), |ε| = 1 →
  |f 0| ≤ A → |f 1| ≤ B → |dotProduct f z| ≤ m → |dotProduct f v| ≤ h →
  low ≤ dotProduct f v →
    (∀ t ∈ ([(L 0,v 0,B),(L 1,v 1,A),(cross L z,cross v z,m)] : List (ℝ × ℝ × ℝ)),
      t.2.1 ≠ 0 → ε*t.1/t.2.1 ≤ 0 →
        ε*dotProduct f L ≤ (t.2.2*|cross L v|-low*|t.1|)/|t.2.1|) ∧
    (cross v z ≠ 0 → |dotProduct f L| ≤ (|cross L z| *h+|cross L v| *m)/|cross v z|) ∧
    |f 0| *|cross v z| ≤ h*|z 1| + m*|v 1| ∧
    |f 1| *|cross v z| ≤ h*|z 0| + m*|v 0|

-- part MixedReal
/-- Continuous mixed variables, with q reciprocal to D and F,G the two deviation bounds. -/
structure Mix where
  z : Point
  v : Point
  a : ℝ
  b : ℝ
  q : ℝ
  F : ℝ
  G : ℝ

/-- Six magnitude coordinates in bisection order, leaving q unbisected. -/
def mixCoords (p : Mix) : Vec 6 := ![|p.z 0|, |p.z 1|, |p.v 0|, |p.v 1|, p.a, p.b]

/-- Continuous domain of (E.4), including all of (E.2),(E.5).
The small region leaves q free subject to the sum bound. -/
def mixDomain (d : ℕ) (p : Mix) : Prop :=
  let a := p.a
  let b := p.b
  let g := |dotProduct (planePair a b) p.z|
  let r := |dotProduct (planePair a b) p.v|
  let v := |p.v 0|
  let w := |p.v 1|
  let R := measuredRad p.v p.z v
  let S := measuredRad p.v p.z w
  let T := 2 + 2/p.q
  let M := ‖p.z‖
  let large := 1 ≤ M ∧ M ≤ 6 ∧ 5/4 ≤ ‖p.v‖ ∧ 2 ≤ v+w
  p.a ∈ Set.Icc (0 : ℝ) 1 ∧ p.b ∈ Set.Icc (0 : ℝ) 1 ∧ p.q ∈ Set.Icc (1/2 : ℝ) (3/4) ∧
  g ≤ 1 ∧ r ≤ p.q ∧ 0 ≤ p.F ∧ 0 ≤ p.G ∧
  v ≤ 1+(1-a)*|p.z 0|+(1-b)*|p.z 1|-g ∧ w ≤ 1+oneNorm p.z ∧
  p.F ≤ R-r ∧ p.F ≤ halfBound p.v p.z v a b g ∧
  p.F ≤ supportAt p.v p.z 0 (1-a/2) (1-b/2) (1-g/2) ∧
  p.G ≤ S ∧ S ≤ supportAt p.v p.z 0 1 1 1 ∧
  ((d = 0 ∧ large ∧ p.F ≤ biasBound p.v p.z v a b g) ∨
   (d = 1 ∧ large ∧ T ≤ R) ∨ (d = 2 ∧ M ≤ 1 ∧ T ≤ v+w))

/-- Inequality (E.4) at a single continuous input. -/
def mixGoal (p : Mix) : Prop :=
  let r := |dotProduct (planePair p.a p.b) p.v|
  p.a*(p.F-r) + p.b*p.G ≤ 2+(2-p.a-p.b)*p.q

-- part MixedSound
/-- The two vector orientations assigned to the signed root. -/
def mixSign (i : Fin 12) (p : Mix) : Prop :=
  onRay (posBit i.val 1) p.z ∧ onRay (posBit i.val 0) p.v

/-- A strict continuous violation in this subcell of the indicated mixed root. -/
def mixBad (i : Fin 12) (p : Mix) (c : Cell 6) : Prop :=
  subcell (mixRoot i) c ∧ inCell mScale c (mixCoords p) ∧
  mixSign i p ∧ mixDomain (i.val / 4) p ∧ ¬ mixGoal p

-- part MixedSoundTargets
/-- Every candidate point belongs to the initial box for at least one
compatible sign pair of that very region, including zero components. -/
def Claim.mixEntry : Prop :=
  ∀ d p, mixDomain d p →
    ∃ i : Fin 12, i.val / 4 = d ∧ mixSign i p ∧ inCell mScale (mixRoot i) (mixCoords p)

/-- Leaf safety and preservation of the same real counterexample on contraction. -/
def Claim.mixLocal : Prop :=
  ∀ (i : Fin 12) (p : Mix),
    (∀ c, mixBad i p c → ∃ b, mixContract i c = some b ∧ mixBad i p b) ∧
    conserves (mixNode i) (mixBad i p)

/-- The real inequality is a separate, unconditional target. -/
def Claim.mixed : Prop :=
  ∀ d p, mixDomain d p → mixGoal p

-- part CenterCut
/-- Inclusion of the two row factors independently. -/
def subsetRows (F G : Rows 2) : Prop := ∀ i, F i ⊆ G i
/-- Prediction relative to the midpoint of the selected row interval. -/
def dev (F : Rows 2) (i : Fin 2) (f L : Point) :=
  dotProduct f L - mid (evals (F i) L)

/-- Update by an observation after centering, with scaled disturbance radius e. -/
def centeredCut (F : Rows 2) (L v : Point) (e : ℝ) : Rows 2 :=
  fun i => {f ∈ F i | |dev F i f L - v i| ≤ e}

/-- Both rows with center p and half-difference d lie in S. -/
def pairIn (S : Set Point) (p d : Point) := p+d ∈ S ∧ p-d ∈ S

/-- Normalized medium switch rows, including mandatory use of a qualifying single strip. -/
def selected (D : ℝ) (z v : Point) (F : Rows 2) : Prop :=
  good 1 F ∧ subsetRows F (single z v) ∧
  ∀ i, rad (evals (single z v i) v) ≤ 2+2*D → F i = single z v i

-- part MixUse
/-- A normalized pair in the first row and one second row at the switch.
Here x is the actual next state. Axes have been exchanged and signed once. -/
def atSwitch (D : ℝ) (z v x p l : Point) (a b : ℝ) (F : Rows 2) : Prop :=
  4/3 ≤ D ∧ D ≤ 2 ∧ ‖z‖ ≤ 6 ∧ ¬waitTest D z v ∧ selected D z v F ∧
  0 ≤ a ∧ 0 ≤ b ∧
  (let U := centeredCut F v (D⁻¹ • x) (1/D)
   pairIn (U 0) p (planePair a b) ∧ l ∈ U 1)

/-- Mixed parameters of an actual pair and second row at the switch. -/
def switchPoint (D : ℝ) (z v p l : Point) (a b : ℝ) (F : Rows 2) : Mix :=
  ⟨z,v,a,b,1/D,|dev F 0 p v|,|dev F 1 l v|⟩

-- part MixUseTargets
/-- At the first switch, either choice of history in either row is allowed. -/
def Claim.mixSelection : Prop :=
  ∀ D z v x p l a b F, atSwitch D z v x p l a b F →
    ∃ d, mixDomain d (switchPoint D z v p l a b F)

/-- Applying the scalar inequality bounds the actual prediction difference. -/
def Claim.mixUse : Prop :=
  ∀ D z v x p l a b F, atSwitch D z v x p l a b F →
    mixGoal (switchPoint D z v p l a b F) → |D * dotProduct (planePair a b) x| ≤ P D - 1

/-- (E.6), including the coordinate case z = 0 without division by z. -/
def Claim.mixAxis : Prop :=
  ∀ d p, mixDomain d p → 0 < p.b →
    let g := |dotProduct (planePair p.a p.b) p.z|
    let e := 1-p.b
    p.a*(p.F-2*g+2*e+2*e*g/p.b) ≤ e*(p.q+2*(1-g)) → mixGoal p

-- part Later
/-- Fixed history data for the third and later successors. The actual rows
are in normalized units. x denotes X = x_{j+1}/D. -/
structure Later where
  z : Point
  v : Point
  x : Point
  q : ℝ
  a : ℝ
  b : ℝ
  start : Rows 2
  active : Rows 2
  next : Rows 2
  p : Point
  l : Point
  u : Point
  k : Point

/-- Signed ambiguity direction of the surviving pair. -/
def Later.dir (h : Later) := planePair h.a h.b
/-- Magnitude of its evaluation at Z. -/
def Later.g (h : Later) := |dotProduct h.dir h.z|
/-- Magnitude of its evaluation at V. -/
def Later.r (h : Later) := |dotProduct h.dir h.v|
/-- Magnitude of its evaluation at X. -/
def Later.s (h : Later) := |dotProduct h.dir h.x|
/-- Half the separation of the pair center from the opposite endpoint at X. -/
def Later.F (h : Later) := |dotProduct (h.p-h.u) h.x|/2
/-- Half the corresponding separation in the other row. -/
def Later.G (h : Later) := |dotProduct (h.l-h.k) h.x|/2

/-- A row realizing the endpoint on the other side of the prediction midpoint. -/
def opposite (S : Set Point) (x p u : Point) : Prop :=
  u ∈ S ∧ dotProduct u x =
    if mid (evals S x) ≤ dotProduct p x then sInf (evals S x) else sSup (evals S x)

/-- The four domain numbers are 0, 1, 2, 3. At a centered observation on Z
a subset may be kept. Domains 0, 1 and 3 use the whole single-observation set. -/
def termDomain (d : ℕ) (h : Later) : Prop :=
  let M := ‖h.z‖
  let q := h.q
  let first := 1+q/2 ≤ ‖h.v‖
  let long := 2+2/q ≤ oneNorm h.v
  let medium := 1/2 ≤ q ∧ q ≤ 3/4
  ((d = 0 ∧ medium ∧ M ≤ 1 ∧ long ∧ first) ∨
   (d = 1 ∧ medium ∧ 1 ≤ M ∧ M ≤ 1/q ∧ 2 ≤ oneNorm h.v ∧ first) ∨
   (d = 2 ∧ medium ∧ 1/q ≤ M ∧ M ≤ 3/(2-q) ∧ 1 ≤ ‖h.v‖) ∨
   (d = 3 ∧ 1/4 ≤ q ∧ q ≤ 1/2 ∧ M ≤ 2 ∧ long ∧ first)) ∧
  q ≤ ‖h.x‖ ∧ 0 ≤ h.a ∧ 0 ≤ h.b ∧
  good 1 h.start ∧ good 1 h.active ∧ good 1 h.next ∧
  subsetRows h.active (centeredCut h.start h.z h.v 1) ∧
  subsetRows h.next (centeredCut h.active h.v h.x q) ∧
  (d ≠ 2 → h.start = prior 2 1 ∧ h.active = single h.z h.v) ∧
  pairIn (h.next 0) h.p h.dir ∧ h.l ∈ h.next 1 ∧ h.s ≤ q^2 ∧
  opposite (h.next 0) h.x h.p h.u ∧ opposite (h.next 1) h.x h.l h.k

/-- Inequality (E.7) in normalized variables. -/
def termGoal (h : Later) : Prop :=
  h.a*(h.F-3*h.s/2) + h.b*h.G ≤ h.q*(2+(2-h.a-h.b)*h.q)

/-- The same two candidate rows and the other row also explain the next observation. -/
def lastSurvival (h : Later) (y : Point) : Prop :=
  let U := centeredCut h.next h.x (h.q^2 • y) (h.q^2)
  pairIn (U 0) h.p h.dir ∧ h.l ∈ U 1

-- part LaterTargets
/-- Outward inputs from (E.2), (E.10) and the two successive strips. -/
def Claim.laterBounds : Prop :=
  ∀ d h, termDomain d h →
    h.a ≤ 1 ∧ h.b ≤ 1 ∧ h.g ≤ 1 ∧ h.r ≤ h.q ∧ h.s/2 ≤ h.F ∧
    |h.v 0| ≤ 1+(1-h.a/2)*|h.z 0|+(1-h.b/2)*|h.z 1|-3*h.g/2 ∧
    |h.v 1| ≤ 1+oneNorm h.z ∧
    (d ≠ 2 → |h.v 0| ≤ 1+(1-h.a)*|h.z 0|+(1-h.b)*|h.z 1|-h.g) ∧
    |dev h.next 0 h.p h.x| ≤ h.F-h.s/2 ∧ |dev h.next 1 h.l h.x| ≤ h.G

/-- (E.7) returns to the actual prediction at y with the factor D². -/
def Claim.terminalUse : Prop :=
  ∀ d h y, termDomain d h → lastSurvival h y → termGoal h →
    |(1/h.q) * dotProduct h.dir y| ≤ P (1/h.q) - 1

-- part Actual
/-- An element of D₁, D₂ or D* in (E.16). Only the star case fixes p. -/
inductive Family
  | first | second | star
  deriving DecidableEq

/-- Underlying row of a difference family, with the star in the first row. -/
def Family.row : Family → Fin 2
  | .second => 1
  | _ => 0

/-- Actual signed half-differences of selected rows, fixing p in the star family. -/
def difference (h : Later) (i : Family) : Set Point :=
  let S := h.active i.row
  {f | ∃ u ∈ S, ∃ v ∈ S, (i = .star → u = h.p) ∧
    (f = (2 : ℝ)⁻¹ • (u-v) ∨ f = (2 : ℝ)⁻¹ • (v-u))}

/-- Bound Mᵢ for the evaluation at Z in (E.10) and the following display. -/
def widthZ (h : Later) (i : Fin 2) :=
  min 1 ((1+oneNorm h.z-|h.v i|)/2)
/-- Radius of the actual selected row at V. -/
def radiusV (h : Later) (i : Fin 2) :=
  rad (evals (h.active i) h.v)
/-- Bound Hᵢ for the evaluation at V in (E.11). -/
def widthV (h : Later) (i : Fin 2) :=
  min h.q ((h.q+radiusV h i-|h.x i|)/2)

/-- Coordinate caps of the relaxed difference family. -/
def caps (h : Later) (i : Family) : Point :=
  if i = .star then ![1-h.a/2,1-h.b/2] else ![1,1]
/-- Symmetric half-width on Z, reduced for the pair center. -/
def slabWidth (h : Later) (i : Family) :=
  widthZ h i.row - if i = .star then h.g/2 else 0
/-- Outer rectangle and slab Cᵢ containing the actual differences. -/
def relaxed (h : Later) (i : Family) :=
  sliced h.z 0 (caps h i 0) (caps h i 1) (slabWidth h i)
/-- Upper support hᵢ of the symmetric outer set. -/
def capSupport (h : Later) (i : Family) (L : Point) :=
  sSup (evals (relaxed h i) L)

/-- (E.14) on the two coordinate pairs for the preceding observation. -/
def axisDual (L z : Point) (c : Point) (low ε : ℝ) : ℝ :=
  let cut := fun (j : Fin 2) (r : ℝ) =>
    if z j ≠ 0 ∧ ε*L j/z j ≤ 0 then
      min r ((c (1-j)*|cross L z|-low*|L j|)/|z j|)
    else r
  cut 1 (cut 0 (c 0*|L 0|+c 1*|L 1|))

/-- Sum of signed estimates using the preceding centered observation. -/
def oldPair (h : Later) (i : Family) (L : Point) : ℝ :=
  let low := |h.v i.row|-1 + if i = .second then 0 else h.g
  let sum := fun ε =>
    axisDual L h.z (caps h i) (low + if i = .star then h.g/2 else 0) ε +
    axisDual L h.z ![1,1] low (-ε)
  max (sum 1) (sum (-1))

/-- Bound Wᵢ from the actual selected rows in the given domain. -/
def rowBound (d : ℕ) (h : Later) (i : Family) (L : Point) :=
  if d = 2 then oldPair h i L
  else if i = .star then halfBound L h.z |h.v 0| h.a h.b h.g
  else measuredRad L h.z |h.v i.row|

/-- Minimum in (E.16), applicable to actual differences. -/
def beta (d : ℕ) (h : Later) (i : Family) (L : Point) :=
  min (capSupport h i L) (rowBound d h i L)

/-- Both directed terms from one minimizing row in (E.13). -/
def pairedWitness (h : Later) (i : Family) (p u : Point) (r F : ℝ) : Prop :=
  let j := i.row
  let σ := sign (h.x j)
  ∃ f ∈ h.active j, (∀ a ∈ h.active j, σ*dotProduct f h.v ≤ σ*dotProduct a h.v) ∧
    (let ω := (σ/2) • (p-f)
     let ω' := (σ/2) • (u-f)
     ω ∈ difference h i ∧ ω' ∈ difference h (if j = 0 then .first else .second) ∧
     |h.x j|-h.q+3*r/2 ≤ dotProduct ω h.v ∧ |h.x j|-h.q+r ≤ dotProduct ω' h.v ∧
     F = |dotProduct (ω-ω') h.x|)

-- part ActualTargets
/-- (E.11) and (E.12). The radii in this statement are the actual radii. -/
def Claim.laterWidths : Prop :=
  ∀ d h, termDomain d h →
    h.g ≤ widthZ h 0 ∧ h.r ≤ widthV h 0 ∧
    |h.x 0| ≤ h.q + radiusV h 0-2*h.r ∧ |h.x 1| ≤ h.q + radiusV h 1 ∧
    |dotProduct (h.p-h.u) h.v|/2 ≤ widthV h 0 - h.r/2 ∧
    |dotProduct (h.l-h.k) h.v|/2 ≤ widthV h 1 ∧
    (d ≠ 2 →
      (∀ i, radiusV h i = measuredRad h.v h.z |h.v i|) ∧
      |h.x 0| ≤ h.q-h.r+biasBound h.v h.z |h.v 0| h.a h.b h.g)

/-- (E.13), with one common signed minimizing row in each difference. -/
def Claim.terminalPair : Prop :=
  ∀ d h, termDomain d h →
    pairedWitness h .star h.p h.u h.r h.F ∧ pairedWitness h .second h.l h.k 0 h.G

/-- (E.16) and (E.17). The second bound is required only for actual differences.
A support maximizer in the outer slab need not be an actual difference. -/
def Claim.actual : Prop :=
  ∀ d h, termDomain d h →
    (∀ i, difference h i ⊆ relaxed h i ∧
      ∀ L ∈ [h.v,h.x], ∀ f ∈ difference h i, |dotProduct f L| ≤ beta d h i L) ∧
    radiusV h 0 ≤ beta d h .first h.v ∧ radiusV h 1 ≤ beta d h .second h.v ∧
    |h.x 0| ≤ h.q-3*h.r/2+beta d h .star h.v ∧
    h.F ≤ beta d h .star h.x ∧ h.G ≤ beta d h .second h.x

-- part TerminalSound
/-- Magnitude coordinates followed by a, b and q in terminal split order. -/
def termCoords (h : Later) : Vec 9 :=
  ![|h.z 0|,|h.z 1|,|h.v 0|,|h.v 1|,|h.x 0|,|h.x 1|,h.a,h.b,h.q]
/-- Three vector orientations of a terminal root. -/
def termSign (i : Fin 32) (h : Later) : Prop :=
  onRay (posBit i.val 2) h.z ∧ onRay (posBit i.val 1) h.v ∧ onRay (posBit i.val 0) h.x

/-- A strict continuous violation in this subcell of the indicated terminal root. -/
def termBad (i : Fin 32) (h : Later) (c : Cell 9) : Prop :=
  subcell (termRoot i) c ∧ inCell tScale c (termCoords h) ∧
  termSign i h ∧ termDomain (i.val / 8) h ∧ ¬ termGoal h

-- part TerminalSoundTargets
/-- All four real domains and all compatible signs, including equality faces. -/
def Claim.termEntry : Prop :=
  ∀ d h, termDomain d h →
    ∃ i : Fin 32, i.val / 8 = d ∧ termSign i h ∧ inCell tScale (termRoot i) (termCoords h)

/-- A strict violation survives even the reverse cuts that apply only to violations. -/
def Claim.termLocal : Prop :=
  ∀ (i : Fin 32) (h : Later),
    (∀ c, termBad i h c → ∃ b, termContract i c = some b ∧ termBad i h b) ∧
    conserves (termNode i) (termBad i h)

/-- The real inequality in all four domains is a separate, unconditional target. -/
def Claim.terminal : Prop :=
  ∀ d h, termDomain d h → termGoal h

-- part Reflection
/-- Three genuine centering actions. At the end of the block only the
true row and the disturbance are needed, without an extra centering action. -/
def centerBlock (F : ℕ → Rows 2) (x : ℕ → Point) (A : Plant 2) : Prop :=
  (∀ j ≤ 2, fits (F j) A ∧ (∀ i, IsCompact (F j i) ∧ Convex ℝ (F j i)) ∧
    ‖x (j+1) - (A *ᵥ x j + predict (F j) (x j))‖ ≤ 1) ∧
  ∀ j < 2, ∀ i, F (j+1) i ⊆ update (F j) (x j) (x (j+1) - predict (F j) (x j)) i

/-- Each coordinate interval in each row has radius at most D. -/
def spanBound (D : ℝ) (F : Rows 2) : Prop :=
  ∀ i j, rad (evals (F i) (axis j)) ≤ D

/-- Each row lies in a translate of the same nonsingular image of the unit square. -/
def parallelBox (M : Plant 2) (F : Rows 2) : Prop :=
  M.det ≠ 0 ∧ ∀ i, ∃ c, ∀ r ∈ F i, ∃ a ∈ box 2 1, r = c + a ᵥ* M

-- part ReflectionTargets
/-- Proposition 3.2, including both choices of enclosing parallelogram. -/
def Claim.reflections : Prop :=
  ∀ D : ℝ, 0 < D → ∀ F x A, centerBlock F x A → spanBound D (F 0) →
    (∀ M, parallelBox M (F 0) → ‖x 3‖ ≤ 1+3*|M.det|+3*D) ∧
    (∃ M, parallelBox M (F 0) ∧ |M.det| = D^2) ∧
    (∀ z y : Point, 0 < ‖z‖ → (∀ i, ∀ r ∈ F 0 i, |dotProduct r z - y i| ≤ 1) →
      ∃ M, parallelBox M (F 0) ∧ |M.det| = D/‖z‖)

/-- Proposition 3.3, together with the sharp limiting family (3.1). -/
def Claim.passive : Prop :=
  ∀ D : ℝ, 0 < D →
    (∀ F x A, centerBlock F x A → spanBound D (F 0) → ‖x 3‖ ≤ passivePeak D) ∧
    ∀ ε : ℝ, 0 < ε → ε < min 1 (min (1/(2*D)) (1/(2*D^2))) →
    ∃ (A : Plant 2) (w : Noise 2), fits (prior 2 D) A ∧ legal w ∧
      (let x := state (functional 2 D) A w 0
       x 1 = ![ε,ε] ∧ x 2 = ![1,1-2*D*ε] ∧
       x 3 = ![-1-D+4*D^2*ε,1+2*D-2*D^2*ε] ∧ passivePeak D-6*D^3*ε ≤ ‖x 4‖)

-- part Complete
/-- The original constructions have unrestricted row sets. While waiting,
these are the full rows since the last start. -/
structure Book where
  F : Rows 2
  z : Point
  u : Point
  G : Fin 2 → Point
  phase : Phase

/-- Start a segment with the original prior and a zero command. -/
def startBook (D : ℝ) (z : Point) : Book := ⟨prior 2 D,z,0,0,.waiting⟩

/-- At a switch select the translated strip or the entire eligible history in each row. -/
def switchedRows (D : ℝ) (H : Rows 2) (m : Book) (v : Point) (force : Bool) : Rows 2 :=
  let B := single (D • m.z) v
  fun i =>
    if force = true ∨ rad (evals (B i) v) ≤ 2+2*D then
      (fun f => D • (m.G i + f)) '' B i
    else H i

/-- If large is false use Construction 5.1, otherwise Construction 5.2. -/
def completeStep (large : Bool) (D : ℝ) (m : Book) (v : Point) : Book :=
  let H := update m.F m.z (v-m.u)
  let Z := D • m.z
  let act := fun R => Book.mk R v (onRows R predict v) 0 .centering
  if (large = true ∨ m.phase = .centering) ∧ ‖v‖ ≤ 1 then startBook D v
  else if m.phase = .centering then act H
  else if large = false then
    if waitTest D Z v then ⟨H,v,0,0,.waiting⟩ else act (switchedRows D H m v false)
  else if m.phase = .delayed then act (switchedRows D H m v false)
  else if nowTest D Z v then act (switchedRows D H m v true)
  else ⟨H,v,(-D * gain Z v) • v,translation Z v,.delayed⟩

/-- Replay the full row-set construction to the current state. -/
def completeBook (large : Bool) (D : ℝ) (h : List Point) :=
  (h.drop 1).foldl (completeStep large D) (startBook D 0)

/-- Policy defined by the unrestricted row records. -/
def completePolicy (large : Bool) (D : ℝ) : Policy 2 := fun h => (completeBook large D h).u

-- part CompleteTargets
/-- All-time upper bounds, including paths which never switch or restart.
Both versions at D = 2 are asserted. -/
def Claim.completeSwitch : Prop :=
  ∀ (large : Bool) (D : ℝ), (if large then 2 ≤ D else 4/3 ≤ D ∧ D ≤ 2) →
    let K := completePolicy large D
    K [0] = 0 ∧ peak D K = ENNReal.ofReal (P D) ∧
    ∀ A w, fits (prior 2 D) A → legal w → ∀ t,
      fits (completeBook large D (path K A w 0 t)).F A

-- part Runs
/-- A run may use all records, or the storage variant. Every sample comes
from the one policy, its single fixed plant, and one legal stream. -/
structure Run where
  large : Bool
  bounded : Bool
  D : ℝ
  A : Plant 2
  w : Noise 2

/-- Admissible radius, fixed plant and disturbance for the specified regime. -/
def Run.valid (r : Run) : Prop :=
  (if r.large then 2 ≤ r.D else 4/3 ≤ r.D ∧ r.D ≤ 2) ∧ fits (prior 2 r.D) r.A ∧ legal r.w

/-- Read out stored or unrestricted rows in the same coordinates. -/
def Run.snapshot (r : Run) (h : List Point) : Book :=
  if r.bounded then
    let m := memory r.D (if r.large then largeStep r.D else mediumStep r.D) h
    ⟨readRows m.files,m.z,m.u,m.G,m.phase⟩
  else completeBook r.large r.D h

/-- History law determined by the chosen implementation. -/
def Run.K (r : Run) : Policy 2 := fun h => (r.snapshot h).u
/-- Memory and action on the actual path at time j. -/
def Run.atTime (r : Run) (j : ℕ) := r.snapshot (path r.K r.A r.w 0 j)
/-- State sequence of the specified run from rest. -/
def Run.x (r : Run) := state r.K r.A r.w 0
/-- Regressor preceding time j, multiplied by the entry bound. -/
def Run.Z (r : Run) (j : ℕ) := r.D • r.x (j-1)

/-- Transition to centering at t from waiting or a scalar delay. -/
def Run.switch (r : Run) (t : ℕ) :=
  0 < t ∧ (r.atTime (t-1)).phase ≠ .centering ∧ (r.atTime t).phase = .centering

/-- Centering is required through the preceding action. The final state
may be the restart state. -/
def Run.untilState (r : Run) (t l : ℕ) :=
  r.switch t ∧ ∀ j, t ≤ j → j < l → (r.atTime j).phase = .centering

/-- Coordinatewise convex hull of the row sets from k through l. -/
def Run.hull (r : Run) (k l : ℕ) : Rows 2 :=
  fun i => convexHull ℝ (⋃ j ∈ Set.Icc k l, (r.atTime j).F i)

-- part RunsTargets
/-- (5.16) and the final block argument of Proposition 5.9. Each strip
giving a current prediction is retained through three more actions. -/
def Claim.hulls : Prop :=
  ∀ r : Run, r.valid → ∀ k l, k ≤ l → l ≤ k+3 →
  (∀ j ∈ Set.Icc k l, (r.atTime j).phase = .centering) →
    (∀ j ∈ Set.Icc k l, fits (r.hull j l) r.A ∧
     (r.atTime j).u = predict (r.hull j l) (r.x j) ∧
     ∀ i, IsCompact (r.hull j l i) ∧ Convex ℝ (r.hull j l i) ∧
       evals (r.hull j l i) (r.x j) = evals ((r.atTime j).F i) (r.x j)) ∧
    (∀ i, ∃ c : Point, ∀ f ∈ r.hull k l i, f-c ∈ box 2 r.D) ∧
    (∀ j ∈ Set.Ico k l, ∀ i, r.hull (j+1) l i ⊆
      update (r.hull j l) (r.x j) (r.x (j+1)-(r.atTime j).u) i)

/-- Lemmas 5.6 and 5.8 on the actual histories. -/
def Claim.switchBounds : Prop :=
  ∀ r : Run, r.valid → ∀ t,
    (r.large = false → ∀ l, t+2 ≤ l → r.untilState t l → ‖r.x l‖ ≤ P r.D) ∧
    (r.large = true → r.untilState t (t+3) → (r.atTime (t-1)).phase = .waiting →
      ‖r.Z t‖ < 2 → ‖r.x (t+3)‖ ≤ P r.D)

-- part Frame
/-- Reorder the ambiguity coordinate first and then sign both coordinates. -/
def frame (i : Fin 2) (ε z : Point) : Point :=
  ![ε 0*z i, ε 1*z (other i)]

/-- Both entries are signed units. -/
def signs (ε : Point) : Prop := ∀ i, |ε i| = 1

-- part FrameTargets
/-- Every actual row pair at the second centering action gives a point
of the mixed estimate with the same physical half-difference. -/
def Claim.toMixed : Prop :=
  ∀ r : Run, r.valid → r.large = false → ∀ t, r.untilState t (t+2) →
  ∀ i, ∀ f ∈ (r.atTime (t+1)).F i, ∀ g ∈ (r.atTime (t+1)).F i,
    ∃ ε p l a b F, signs ε ∧
      (let R := frame i ε
       atSwitch r.D (R (r.Z t)) (R (r.x t)) (R (r.x (t+1))) p l a b F ∧
       |dotProduct (f-g) (r.x (t+1))|/2 =
         |r.D * dotProduct (planePair a b) (R (r.x (t+1)))|)

/-- A single signed coordinate frame is used throughout the block.
All four domains use the row pair still possible after observing y. -/
def Claim.toTerminal : Prop :=
  ∀ r : Run, r.valid → ∀ t j, t ≤ j → r.untilState t (j+3) →
  (if r.large then j = t ∧ (r.atTime (t-1)).phase = .waiting ∧ ‖r.Z t‖ < 2
    else ‖r.Z j‖ ≤ 3/(2-1/r.D)) →
  ∀ i, ∀ f ∈ (r.atTime (j+2)).F i, ∀ g ∈ (r.atTime (j+2)).F i,
    ∃ ε d h, signs ε ∧ termDomain d h ∧ (d = 3 ↔ r.large = true) ∧
      (let R := frame i ε
       h.q = 1/r.D ∧ h.z = R (r.Z j) ∧ h.v = R (r.x j) ∧
       h.x = h.q • R (r.x (j+1)) ∧ lastSurvival h (R (r.x (j+2))) ∧
       |dotProduct (f-g) (r.x (j+2))|/2 =
         |r.D * dotProduct h.dir (R (r.x (j+2)))|)

-- part LongBlockTargets
/-- (5.15) at the required three-action block. For the large construction
the bound can be applied with a retained observation at the switch or later. -/
def Claim.lateBlock : Prop :=
  ∀ r : Run, r.valid → ∀ t j, t ≤ j → r.untilState t (j+3) →
    3/(2-1/r.D) ≤ ‖r.Z j‖ →
    ‖r.x (j+3)‖ ≤ 1+3*r.D^2/‖r.Z j‖+3*r.D ∧
    1+3*r.D^2/‖r.Z j‖+3*r.D ≤ P r.D

-- part RationalBox
/-- Closed interval with exact rational endpoints. -/
structure QI where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

/-- Rational product box indexed by the coordinates. -/
abbrev QBox (n : ℕ) := Fin n → QI

/-- Every child interval is ordered and lies in the corresponding parent interval. -/
def underBox (root c : QBox n) :=
  ∀ i, (root i).lo ≤ (c i).lo ∧ (c i).lo ≤ (c i).hi ∧ (c i).hi ≤ (root i).hi

/-- Membership of a real input in a closed rational box. -/
def inQ (c : QBox n) (x : Vec n) : Prop :=
  ∀ i, ((c i).lo : ℝ) ≤ x i ∧ x i ≤ ((c i).hi : ℝ)

/-- First index maximizing weighted length in the unsimplified parent. -/
def qPivot (w : Fin (n+1) → ℚ) (c : QBox (n+1)) :=
  let width := fun i => w i * ((c i).hi - (c i).lo)
  (List.finRange (n+1)).foldl (fun i j => if width i < width j then j else i) 0

/-- Appendix B uses the original box even if the predicate has locally
tightened some of its intervals. -/
def qSplit (w : Fin (n+1) → ℚ) (c : QBox (n+1)) : Decision (QBox (n+1)) :=
  let i := qPivot w c
  let m := ((c i).lo + (c i).hi)/2
  if (c i).lo < m ∧ m < (c i).hi then
    .branch (Function.update c i ⟨(c i).lo,m⟩) (Function.update c i ⟨m,(c i).hi⟩)
  else .fail

/-- Maximum of u times x minus y times u squared on the interval from zero to a. -/
def quadraticQ (x y a : ℚ) :=
  let u := if y = 0 then a else min a (x/(2*y))
  u*(x-y*u)
/-- Exact rational version of the radius loss function from Lemma 4.2. -/
def phiQ (x : ℚ) := 1+x+(max 0 (x-1))^2/4

-- part QBoxTargets
/-- All points of each rational parent are retained, including the common face. -/
def Claim.rationalSplit : Prop :=
  ∀ n : ℕ, ∀ (w : Fin (n+1) → ℚ) (c l r : QBox (n+1)),
    underBox c c → qSplit w c = .branch l r →
    underBox c l ∧ underBox c r ∧ ∀ x, inQ c x ↔ inQ l x ∨ inQ r x

/-- The maximum is over a real interval, including the zero quadratic coefficient. -/
def Claim.quadratic : Prop :=
  ∀ x y a : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ a →
    IsGreatest ((fun u : ℝ => u*(x-y*u)) '' Set.Icc 0 (a : ℝ)) (quadraticQ x y a : ℝ)

-- part HighBox
/-- First closing reason in the nonnegative-slope subdivision. -/
inductive HighClose
  | old | state | empty | large | small | corner | direct | signed
  deriving DecidableEq, Repr

/-- Initial intervals for f,e,s,t in §B.2. -/
def highRoot : QBox 4 :=
  let D : ℚ := 4/3
  let unit : QI := ⟨0,1⟩
  let full : QI := ⟨0,1+2*D*(1+D)⟩
  ![unit,unit,full,full]

/-- B.2. Two passes on M, then one update of N, with distinct guards. -/
def highLeaf (c : QBox 4) : Option HighClose := Id.run do
  let D : ℚ := 4/3
  let q : ℚ := 3/4
  let T := 2+2*D
  let C := 2+2*q
  let P₀ := 1+D*T
  let ⟨f,F⟩ := c 0
  let ⟨e,E⟩ := c 1
  let ⟨s,S₀⟩ := c 2
  let ⟨t,H₀⟩ := c 3
  if T < f*s+e*t then return some .old
  let S := if 0 < f then min S₀ ((T-e*t)/f) else S₀
  let H := if 0 < e then min H₀ ((T-f*s)/e) else H₀
  let h := if 1 ≤ 2*e then 1/e-f else 0
  let Z := phiQ (D*h)
  let S := if 1 ≤ 2*e then min S Z else
    if 1 ≤ 2*f then min S (phiQ (D*(2-f))+D*P₀*(1-2*e)) else S
  if S < s ∨ H < t then return some .state
  let M := if 1 ≤ 2*e then D*Z else D*P₀
  let mut M := if 0 < f then min M ((P₀-s)/(2*f)) else M
  let N := if 0 < e then min (D*P₀) ((P₀-s)/(2*e)) else D*P₀
  if 1 ≤ 2*e ∧ 1 < s then
    for _ in [0:2] do
      if M ≤ 0 then return some .empty
      let z := h-(s-1)/M
      if z < 0 then return some .empty
      if z < q then M := min M (D+D*D*z)
  let N := if 1 < 2*e then min N ((1+M-s)/(2*e-1)) else N
  if M < 0 ∨ N < 0 then return some .empty
  if 1 ≤ 2*f ∧ 1 ≤ 3*e ∧ 2*e < 1 then
    let x := D*(1/e-f)
    if x ≤ 3 ∧ phiQ x < s ∧ 1+(1-f)*M+(1/2-e)*N < s then
      M := min M (D*phiQ (D*(1/(2*e)-f)))
  M := max M (1/1000000)
  let N := max N (1/1000000)
  let j := max 0 (max (s-1+min 0 ((2*f-1)*M)) (t-1-M))
  let j := if 1 ≤ 2*f then max j ((s-1+(2*f-1)*(t-1))/(2*f)) else j
  if N < j then return some .empty
  let u := min q (max 0 (j-D)/D^2)
  let z := M-min (u*j) (u*M/(1+u))
  let rate := min (s/M) (t/N)
  let w := min q (max 0 (t-1)/D)
  let L := max (max 0 (rate*(t-1)))
    (max (s*(s+t-2-2*(1-e)*N)/(2*M)) (min (t*w) (s*w/(1+w))))
  let b := if z < t-1 then N else j
  let L := if 0 < b then max L (t*(b+t-1-z)/(2*b)) else L
  let g := q+F*S
  let y := e*t
  let Y := E*H
  if q+f*s ≤ Y then
    let v := min T (S+H-L)
    let upper := if 0 < t then min E (g/t) else E
    if 2 < E*v-(2-E)*max q (y-F*S) ∨ 2*C < (E+upper)*(q+v) then return none
  if g < y then return some .large
  if S ≤ 1 then return some .small
  if 249/250 ≤ min f e then return some .corner
  let pass := fun (loss cap : ℚ) =>
    let B := min (cap*(g-y)) (min (quadraticQ g S cap) (quadraticQ (g+Y) (2*s) cap))
    let B := if 0 < s ∧ g ≤ 2*y+Y then min B ((g-y)*(y+Y)/(2*s)) else B
    decide (F*g+E*(q+S)+(1-F)*min g Y-e*loss ≤ C ∨ B+E*(q+min T (S+H-loss)) ≤ C)
  if pass L F then return some .direct
  if 1 ≤ 2*e ∧ 1 < s ∧ 0 < h then
    let μ := (s-1)/h
    let aligned := max L (rate*(2*f*μ+s-2-H)/2)
    let oppositeCap := min F (Z/(s*μ))
    if pass aligned F && pass L oppositeCap then return some .signed
  return none

/-- Close by a verified predicate or split the parent with the weights in §B.2. -/
def highNode (c : QBox 4) : Decision (QBox 4) :=
  if (highLeaf c).isSome then .close else qSplit ![6,7,3,2] c

-- part HighCheck
/-- The source fails on an unresolved node at depth greater than 125.
It may still close an already certified leaf at depth 126. -/
def Claim.highTree : Prop :=
  verifyTree highNode 126 highRoot = true

-- part LowBox
/-- First closing reason in the negative-slope subdivision. -/
inductive LowClose
  | corner | domain | sum | slope | kink | slab | crossing | correction
  deriving DecidableEq, Repr

/-- Radius cap, lower reciprocal and lower bound for a in (B.9). -/
def lowParams (ext : Bool) : ℚ × ℚ × ℚ :=
  if ext then (4/3,3/4,16/25) else (617/500,81/100,17/25)

/-- Initial intervals for m,n,s,t,a in §B.5. -/
def lowRoot (ext : Bool) : QBox 5 :=
  let (D,_,a) := lowParams ext
  let P₀ := 1+2*D*(1+D)
  let scale : QI := ⟨0,D*P₀⟩
  let full : QI := ⟨0,P₀⟩
  ![scale,scale,full,full,⟨a,1⟩]

/-- The two candidates for the capped maximum in (B.14). -/
def twoEnds (x y l g v budget : ℚ) :=
  let value := fun z => z*x+y/max 1 (z+v)
  min budget (max (value (max l (min g (1-v)))) (value g))

/-- B.5. A term is omitted if any divisor it needs could be zero.
Only the larger enclosure can close by the correction test. -/
def lowLeaf (ext : Bool) (c : QBox 5) : Option LowClose := Id.run do
  let (D,q,_) := lowParams ext
  let T := 2+2*D
  let C := 2+2*q
  let P₀ := 1+D*T
  let R := D*P₀
  let ⟨m,M⟩ := c 0
  let ⟨n,N⟩ := c 1
  let ⟨s,S⟩ := c 2
  let ⟨t,H⟩ := c 3
  let ⟨a,A⟩ := c 4
  if ext = false ∧ 6/5 ≤ min m n ∧ max M N ≤ 5/4 ∧ 49/50 ≤ a ∧ 33/10 ≤ t then
    return some .corner
  let u := min q (max 0 (m-D)/D^2)
  let v := min q (max 0 (n-D)/D^2)
  let L := twoEnds M N a 1 u (P₀-1)
  let ξ := max 0 (m+n-2*D-(1-a)*(R-m)/a)
  let G := if 0 < ξ then (R-n)/(R-n+ξ) else 1
  let J := twoEnds N M 0 G v (P₀-1)
  let I := 1+L-2*a*m
  let S := min S I
  let H := min H (1+J)
  let goal := C/A-q
  if S < s ∨ H < t ∨ S+H ≤ goal then return some .domain
  let s := max s (goal-H)
  let t := max t (goal-S)
  let k := min (min H (T-a*s)) (min (H/(a+u)) (H/(a+min q (max 0 (s-1)/D))))
  let k := if 0 < n then min k (min (H*(1+M)/n) (H*(1+L-s)/(2*n))) else k
  if k+S ≤ goal then return some .sum
  let r := if 0 < t then min (2*A) ((q+T)/t) else 2*A
  let r := if 0 < t ∧ 0 < m ∧ 0 < n then min r (q/t+(1+J-t)*(1/n+S/(t*m))/2) else r
  let c₀ := 2*a-1-r
  let val := k-min (c₀*s) (c₀*S)
  if val ≤ goal then return some .slope
  if k+(1-2*a)*s+r*k/a ≤ goal then return some .kink
  if n ≤ 0 then return none
  let offset := H*I/(2*n)
  let slope := r+H/(2*n)
  let extra := max 0 (r/a-1)*max 0 (k-a*s)
  let slab := slope*S+offset+extra
  if slab ≤ goal then return some .slab
  let val := min val slab
  let val := if 0 < c₀ then min val ((slope*k+c₀*offset)/(slope+c₀)) else val
  if val ≤ goal then return some .crossing
  if ext = false ∨ goal+1/5 < val then return none
  if min m s ≤ 0 ∨ 7/5 < S ∨ t < 3 ∨ 4 < H ∨ m*t < S*N ∨
      (8/25)*min m n < 1+J-t ∨ a < r ∨ goal < slab-(2*a-1)*s then return none
  let bound := 1/5+(1+L-s)*H/(2*n)
  if 2233/500 < bound then return none
  if 7/2 < quadraticQ (203/250+bound+53/100*S) (m*t/N) 1 then return none
  return some .correction

/-- Close by the selected enclosure's test or split with the weights in §B.5. -/
def lowNode (ext : Bool) (c : QBox 5) : Decision (QBox 5) :=
  if (lowLeaf ext c).isSome then .close else qSplit ![4,4,3,4,25] c

-- part LowCheck
/-- Both enclosures, including the separate analytic leaf at the cubic root. -/
def Claim.lowTrees : Prop :=
  ∀ e, verifyTree (lowNode e) 126 (lowRoot e) = true

-- part CoeffTape
/-- Common pre-correction hypothesis for full history and Proposition 5.9.
Coordinate intervals nest. The row sets themselves may forget older strips. -/
structure Tape where
  D : ℝ
  A : Plant 2
  w : Noise 2
  x : ℕ → Point
  F : ℕ → Rows 2

/-- Coordinate radii normalized by the plant bound at time j. -/
def Tape.radAt (r : Tape) (j : ℕ) := widths r.D (r.F j)
/-- Both weighted inequalities of (4.1) at time j. -/
def Tape.invariant (r : Tape) (j : ℕ) : Prop :=
  ∀ i, r.radAt j i i * |r.x j i| + r.radAt j i (other i) * |r.x j (other i)| ≤ 2+2*r.D

/-- Uncorrected trajectory through the next state with nested coordinate projections and two
strips. -/
def Tape.trace (r : Tape) (t : ℕ) : Prop :=
  0 < r.D ∧ r.D ≤ 4/3 ∧ legal r.w ∧ r.x 0 = 0 ∧ r.F 0 = prior 2 r.D ∧
  (∀ k ≤ t+1, good r.D (r.F k) ∧ fits (r.F k) r.A) ∧
  ∀ k ≤ t,
    r.x (k+1) = r.A *ᵥ r.x k + coefficients (r.F k) (r.x k) + r.w k ∧
    (∀ i j, evals (r.F (k+1) i) (axis j) ⊆ evals (r.F k i) (axis j)) ∧
    ∀ j ∈ Set.Icc (k-1) k, ∀ i, ∀ f ∈ r.F (k+1) i,
      |dotProduct f (r.x j) - (r.x (j+1) - coefficients (r.F j) (r.x j)) i| ≤ 1

/-- The scalar data always come from one ordered row at one time of a real history. -/
structure Trial extends Tape where
  t : ℕ
  i : Fin 2

/-- Uncorrected trace and the induction hypothesis through the current state. -/
def Trial.ready (p : Trial) := p.trace p.t ∧ ∀ j ≤ p.t, p.invariant j
/-- Coordinate complementary to the row under test. -/
def Trial.j (p : Trial) := other p.i
/-- Preceding state, using the initial zero at the beginning. -/
def Trial.pre (p : Trial) := p.x (p.t-1)
/-- Current regressor. -/
def Trial.z (p : Trial) := p.x p.t
/-- Uncorrected successor. -/
def Trial.after (p : Trial) := p.x (p.t+1)
/-- Magnitude of the preceding component i multiplied by D. -/
def Trial.m (p : Trial) := |p.D*p.pre p.i|
/-- Magnitude of the preceding component j multiplied by D. -/
def Trial.nMag (p : Trial) := |p.D*p.pre p.j|
/-- Current magnitude in coordinate i. -/
def Trial.s (p : Trial) := |p.z p.i|
/-- Current magnitude in coordinate j, denoted t in Appendix B. -/
def Trial.v (p : Trial) := |p.z p.j|
/-- Current normalized radius in row i, coordinate i. -/
def Trial.f (p : Trial) := p.radAt p.t p.i p.i
/-- Current normalized radius in row i, coordinate j. -/
def Trial.e (p : Trial) := p.radAt p.t p.i p.j
/-- Current normalized radius in row j, coordinate j. -/
def Trial.G (p : Trial) := p.radAt p.t p.j p.j
/-- Current normalized radius in row j, coordinate i. -/
def Trial.H (p : Trial) := p.radAt p.t p.j p.i
/-- New normalized radius in row i, coordinate i. -/
def Trial.a (p : Trial) := p.radAt (p.t+1) p.i p.i
/-- New normalized radius in row i, coordinate j. -/
def Trial.b (p : Trial) := p.radAt (p.t+1) p.i p.j
/-- Successor magnitude in component i divided by D. -/
def Trial.U (p : Trial) := |p.after p.i|/p.D
/-- Successor magnitude in component j divided by D. -/
def Trial.V (p : Trial) := |p.after p.j|/p.D
/-- Actual maximum deviation about the box center of row j, divided by D. -/
def Trial.r (p : Trial) :=
  let S := p.F p.t p.j
  sSup ((fun f => |dotProduct (f-center S) p.z| / p.D) '' S)
/-- The second slope in b is nonnegative, including equality. -/
def Trial.high (p : Trial) := 2*p.a*p.v ≤ 1/p.D + p.r
/-- Excess over the next weighted bound in units divided by D. -/
def Trial.excess (p : Trial) := p.a*p.U+p.b*p.V-(2+2/p.D)
/-- All three correction tests on data through the current time. -/
def Trial.test (p : Trial) :=
  trigger p.D p.pre p.z (p.radAt (p.t-1)) (p.radAt p.t) p.i
/-- The correction is enabled and suffices for the excess in row i. -/
def Trial.remedy (p : Trial) := threshold < p.D ∧ p.test ∧ p.excess ≤ p.a/5

-- part CoeffReal
/-- Real function in the auxiliary estimate for coordinate radii in §4. -/
def phi (x : ℝ) := 1+x+(max 0 (x-1))^2/4
/-- Weighted sum from the preceding row intervals, called L₀ in §4. -/
def Trial.L (p : Trial) :=
  let r := p.radAt (p.t-1) p.i
  r p.i*p.m + r p.j*p.nMag
/-- Scaled transverse bound in §B.3 at a lower reciprocal q. -/
def Trial.R (p : Trial) (q : ℝ) := (q+p.r)/p.v
/-- Sufficient scalar bound W, retaining the true reciprocal in the U term. -/
def Trial.W (p : Trial) (q : ℝ) :=
  p.U-1/p.D+p.b*p.v*p.R q/p.a
/-- The sufficient nonnegative-slope inequality (B.2). -/
def Trial.htest (p : Trial) : Prop :=
  p.a*(3/4+p.f*p.s+p.e*p.v-2*max (p.a*p.s) (p.e*p.v)) + p.e*(3/4+p.r) ≤ 7/2

-- part CoeffAnalytic
/-- (4.2), (4.3), Lemma 4.2 and the signed inequality before correction.
The variable v is the magnitude called t in Appendix B. -/
def Claim.coeffData : Prop :=
  ∀ p : Trial, p.ready →
    |p.a*p.s-p.b*p.v| ≤ 1/p.D ∧
    p.U ≤ 1/p.D+p.f*p.s+p.e*p.v-2*max (p.a*p.s) (p.b*p.v) ∧
    p.V ≤ 1/p.D+p.r ∧ p.r ≤ p.G*p.v+p.H*p.s ∧
    p.s ≤ 1+p.L-2*max (p.f*p.m) (p.e*p.nMag) ∧
    (let G₀ := p.radAt (p.t-1) p.j p.j
     let H₀ := p.radAt (p.t-1) p.j p.i
     p.v ≤ 1+G₀*p.nMag+H₀*p.m-2*max (p.G*p.nMag) (p.H*p.m)) ∧
    (1/2 ≤ p.e → p.s ≤ phi (p.D*(1/p.e-p.f))) ∧
    (p.e < 1/2 → 1/2 ≤ p.f → p.s ≤ phi (p.D*(2-p.f))+p.D*P p.D*(1-2*p.e)) ∧
    (0 < p.nMag → 0 < p.v → (1/2 ≤ p.a ∨ oriented p.D p.pre p.z (p.radAt p.t) p.i) →
      ∀ σ : ℝ, |σ| = 1 →
      let b := p.z p.i*p.z p.j*(p.D*p.pre p.j)
      let gain₀ := if 1/2 ≤ p.a ∧ b*(p.D*p.pre p.i) < 0 then (2*p.a-1)*p.s else 0
      σ*(p.after p.i/p.D) ≤ 1/p.D+(1+p.L-2*p.a*p.m+σ*sign b*p.s)*p.v/(2*p.nMag)
        - max 0 (p.b*p.v-p.a*p.s)-gain₀)

/-- B.1, the two analytic regimes for the nonnegative slope. -/
def Claim.highCorner : Prop :=
  ∀ p : Trial, p.ready → p.high → p.e*p.v ≤ 3/4+p.f*p.s →
    (p.s ≤ 1 ∨ 249/250 ≤ min p.f p.e) → p.htest

/-- B.4 near the exact cubic equality. No enlargement of the root in W. -/
def Claim.lowCorner : Prop :=
  1233/1000 < threshold ∧ threshold < 617/500 ∧ cubic threshold = 0 ∧
  ∀ p : Trial, p.ready → ¬p.high → p.D ≤ threshold →
    6/5 ≤ min p.m p.nMag → max p.m p.nMag ≤ 5/4 → 49/50 ≤ p.a → 33/10 ≤ p.v →
    p.W (1/threshold) ≤ (2+2/threshold)/p.a-1/threshold

/-- B.1 and B.3. The two slopes require different elimination arguments. -/
def Claim.slopeBounds : Prop :=
  ∀ p : Trial, p.ready →
    (p.high →
      (p.e*p.v ≤ 3/4+p.f*p.s → p.htest) →
      (3/4+p.f*p.s ≤ p.e*p.v →
        p.e*p.r-(2-p.e)*(p.e*p.v-p.f*p.s) ≤ 2 ∧
        (p.e+(3/4+p.f*p.s)/p.v)*(3/4+p.r) ≤ 7) → p.excess ≤ 0) ∧
    (¬p.high → ∀ q : ℝ, 0 < q → q ≤ 1/p.D →
      let K := p.e*p.v
      0 < p.a ∧ 0 < p.v ∧
      p.excess ≤ p.a*(p.W q+q)-2-2*q-(2-p.a-p.b)*(1/p.D-q) ∧
      p.W q ≤ K+(1-2*p.a)*p.s+p.R q*min p.s (K/p.a) ∧
      p.W q ≤ p.f*p.s+K ∧
      (1/2 ≤ p.a → 0 < p.nMag →
        p.W q ≤ p.R q*p.s+p.v/(2*p.nMag)*(1+p.L-2*p.a*p.m+p.s)
          +max 0 (p.R q/p.a-1)*max 0 (K-p.a*p.s)))

/-- Lemma 4.5 for actual trajectories of either form of coefficient storage. -/
def Claim.interval : Prop :=
  ∀ p : Trial, p.ready → 0 < p.excess → p.remedy

-- part BLink
/-- Projection to the four subdivision coordinates in §B.2. -/
def highPoint (p : Trial) : Vec 4 := ![p.f,p.e,p.s,p.v]
/-- Projection to the five subdivision coordinates in §B.5. -/
def lowPoint (p : Trial) : Vec 5 := ![p.m,p.nMag,p.s,p.v,p.a]

/-- Use precisely the enclosure corresponding to the actual side of the cubic threshold. -/
def lowCase (ext : Bool) (p : Trial) : Prop :=
  p.ready ∧ ¬p.high ∧ (ext = true ↔ threshold < p.D)

-- part HighSoundTargets
/-- All real nonnegative-slope inputs are covered. -/
def Claim.highEntry : Prop :=
  ∀ p : Trial, p.ready → p.high → inQ highRoot (highPoint p)

/-- Each of the eight first closing reasons is required to imply the
uncorrected bound on the original closed box. -/
def Claim.highLocal : Prop :=
  ∀ c reason, underBox highRoot c → highLeaf c = some reason →
    ∀ p : Trial, p.ready → p.high → inQ c (highPoint p) → p.excess ≤ 0

-- part LowSoundTargets
/-- The positive lower bound on a uses strict violation. -/
def Claim.lowEntry : Prop :=
  ∀ ext p, lowCase ext p → 0 < p.excess → inQ (lowRoot ext) (lowPoint p)

/-- A correction leaf must substantiate the test for any actual violation.
Other leaves rule out a violation, even if a feasible state occupies the box. -/
def Claim.lowLocal : Prop :=
  ∀ ext c reason, underBox (lowRoot ext) c → lowLeaf ext c = some reason →
    ∀ p : Trial, lowCase ext p → inQ c (lowPoint p) → 0 < p.excess →
      reason = .correction ∧ ext = true ∧ p.remedy

-- part CoeffUse
/-- Two-strip coefficient centering without correction. -/
def plainStep (m : Memory) (v : Point) : Memory :=
  let f := beforeSmall m v
  ⟨f,v,onRows (readRows f) coefficients v,0,.waiting⟩

/-- Observations, states and rows for either storage mode, with or without correction. -/
def makeTape (D : ℝ) (A : Plant 2) (w : Noise 2) (bounded change : Bool) : Tape :=
  let step := if change then smallStep D else plainStep
  let K := if bounded then online D step else if change then corrected D else coefficient 2 D
  let F := fun j =>
    let h := path K A w 0 j
    if bounded then readRows (memory D step h).files else rowsAt (prior 2 D) K h
  ⟨D,A,w,state K A w 0,F⟩

/-- An enabled trigger at time t and coordinate i. -/
def Tape.event (r : Tape) (t : ℕ) (i : Fin 2) : Prop :=
  threshold < r.D ∧ trigger r.D (r.x (t-1)) (r.x t) (r.radAt (t-1)) (r.radAt t) i

/-- First enabled trigger, before any earlier component has fired. -/
def Tape.first (r : Tape) (t : ℕ) (i : Fin 2) : Prop :=
  r.event t i ∧ ∀ j < t, ∀ k, ¬r.event j k

/-- Post-correction inequalities (4.14) at time t for the same coordinate order. -/
def Tape.later (r : Tape) (t : ℕ) (i : Fin 2) : Prop :=
  ‖r.x t‖ ≤ P r.D ∧ |r.x t (other i)| ≤ 13/4 ∧
    r.radAt t i i * |r.x t i| + r.radAt t i (other i) * |r.x t (other i)| ≤ 2+2*r.D

-- part CoeffUseTargets
/-- The abstract tape conditions hold for full and two-strip uncorrected histories. -/
def Claim.coeffTrace : Prop :=
  ∀ D : ℝ, 0 < D → D ≤ 4/3 → ∀ A w, fits (prior 2 D) A → legal w →
    ∀ b t, (makeTape D A w b false).trace t

/-- At the first trigger the *new* row sets are the same for that step
because the residual is invariant. All later updates use actual successors. -/
def Claim.afterTrigger : Prop :=
  ∀ D : ℝ, 0 < D → D ≤ 4/3 → ∀ A w, fits (prior 2 D) A → legal w →
  ∀ b, let r := makeTape D A w b false
       let u := makeTape D A w b true
       (∀ j, (∀ l < j, ∀ i, ¬r.event l i) → r.invariant j ∧ r.x j = u.x j ∧ r.F j = u.F j) ∧
       ∀ t i, r.first t i →
         u.F (t+1) = r.F (t+1) ∧
         u.x (t+1) = r.x (t+1) - shift D (r.x (t-1)) (r.x t) i • axis i ∧
         ∀ j, t < j → u.later j i

/-- Proposition 4.1, a four-step fixed-plant witness for coefficient centering. -/
def Claim.coeffAttack : Prop :=
  ∀ D : ℝ, 1 < D →
    let q := min D ((1+Real.sqrt 3)/2)
    let L := P D + D*((4*q^2-2*q)*D-2*q-2)/(1+4*q)
    (threshold < D → P D < L) ∧
    ((1+Real.sqrt 3)/2 ≤ D → L = 1+(3-Real.sqrt 3)*D+(1+Real.sqrt 3)*D^2) ∧
    ∃ A w, fits (prior 2 D) A ∧ legal w ∧ L ≤ ‖state (coefficient 2 D) A w 0 4‖

-- part Homogeneous
/-- A vertex is in primitive integer homogeneous coordinates, denominator last.
The same type also represents a linear form, constant coefficient last. -/
abbrev HVec (n : ℕ) := Fin n → ℤ
/-- Ordered family of n homogeneous vertices in affine dimension n minus one. -/
abbrev Simplex (n : ℕ) := Fin n → HVec n

/-- Coordinate unit vector in integral homogeneous coordinates. -/
def atom (i : Fin n) : HVec n := fun j => if i = j then 1 else 0
/-- Integral pairing of a linear form with a vertex, also used for squared lengths. -/
def hdProd (x y : HVec n) := ((List.finRange n).map fun i => x i*y i).sum
/-- Multiply each homogeneous coordinate by an integer. -/
def hscale (c : ℤ) (x : HVec n) : HVec n := fun j => c*x j
/-- Entrywise equality of integer vectors. -/
def sameH (x y : HVec n) : Bool := List.ofFn x == List.ofFn y
/-- Tabulate to avoid re-evaluating chains of homogeneous cuts. -/
def tabulateH (xs : List (HVec n)) : List (HVec n) :=
  let data := xs.map Array.ofFn
  data.map fun a i => a[i.val]?.getD 0

/-- Divide by the positive greatest common divisor, leaving the zero vector unchanged. -/
def primH (x : HVec n) : HVec n :=
  let g := (List.ofFn x).foldl (fun d v => Nat.gcd d v.natAbs) 0
  if g ≤ 1 then x else fun i => x i / (g : ℤ)
/-- Keep only the first occurrence under the given equality test. -/
def uniqueBy {α : Type} (eq : α → α → Bool) (l : List α) : List α :=
  l.foldl (fun r x => if r.any (eq x) then r else r ++ [x]) []

/-- Exact rank by integral elimination on the current pivot column. -/
def rankH (xs : List (HVec n)) : ℕ :=
  let step := fun (s : ℕ × List (HVec n)) (i : Fin n) =>
    match s.2.find? (fun v => v i != 0) with
    | none => s
    | some u =>
      let reduce := fun v : HVec n =>
        if v i = 0 then v else primH (hscale (u i) v - hscale (v i) u)
      (s.1+1,tabulateH (s.2.map reduce))
  ((List.finRange n).foldl step (0,xs)).1

/-- Closed half-space conditions and their retained homogeneous vertices. -/
structure DomainCell (n : ℕ) where
  planes : List (HVec n)
  verts : List (HVec n)

/-- Unit cube with its two coordinate inequalities per axis and all Boolean vertices. -/
def startCube (n : ℕ) : DomainCell (n+1) :=
  let axes := (List.finRange n).map fun i => atom i.castSucc
  let vs := (List.range (2^n)).map fun k => fun i : Fin (n+1) =>
    if i.val = n ∨ k.testBit (n-1-i.val) then (1 : ℤ) else 0
  ⟨axes ++ axes.map (fun f => atom (Fin.last n) - f),vs⟩

/-- The two vertices share active planes of rank n minus two, identifying an edge. -/
def crossing (P : List (HVec n)) (x y : HVec n) : Bool :=
  let shared := P.filter fun f => hdProd x f == 0 && hdProd y f == 0
  decide (n-2 ≤ shared.length) && rankH shared == n-2

/-- Keep only full-dimensional pieces for triangulation. The separate closure
and coverage claims must justify every omitted face. -/
def clipCell (s : DomainCell n) (f : HVec n) : Option (DomainCell n) :=
  let v := fun x => hdProd f x
  if s.verts.all (fun x => decide (0 ≤ v x)) then some s
  else if s.verts.all (fun x => decide (v x ≤ 0)) then none
  else
    let pos := s.verts.filter fun x => decide (0 < v x)
    let neg := s.verts.filter fun y => decide (v y < 0)
    let added := pos.flatMap fun x => (neg.filter (crossing s.planes x)).map fun y =>
      primH (hscale (v x) y - hscale (v y) x)
    let both := (s.verts.filter fun x => decide (0 ≤ v x)) ++ tabulateH added
    let cmp := fun x y => !(List.ofFn y).lex (List.ofFn x)
    some ⟨s.planes ++ [f], (uniqueBy sameH both).mergeSort cmp⟩

/-- Intersect in sequence with the nonnegative half-spaces in the list. -/
def clipAll (s : DomainCell n) (xs : List (HVec n)) := xs.foldlM clipCell s

/-- Recursively cone the first vertex to the facets avoiding it, suppressing duplicate faces. -/
def pyramid (planes : List (HVec n)) : ℕ → List (HVec n) → List (List (HVec n))
  | 0, vs => if vs.length = 1 ∧ rankH vs = 1 then [vs] else []
  | d+1, vs =>
    if rankH vs ≠ d+2 then []
    else if vs.length = d+2 then [vs]
    else
      let x := vs.headD 0
      let fs := (planes.filter fun f => hdProd f x != 0).map fun f =>
        vs.filter (fun v => hdProd f v == 0)
      let ok := fs.filter (fun a => decide (d+1 ≤ a.length) && rankH a == d+1)
      let faces := uniqueBy (fun a b => a.map List.ofFn == b.map List.ofFn) ok
      faces.flatMap fun face => (pyramid planes d face).map (x :: ·)

/-- Triangulation in homogeneous coordinates of a retained full-dimensional cell. -/
def cones (s : DomainCell (n+1)) : List (Simplex (n+1)) :=
  (pyramid s.planes n s.verts).map fun a => fun i => a[i.val]?.getD 0

-- part SimplexSplit
/-- Squared Euclidean length after dehomogenizing the endpoints. -/
def edgeLen (x y : HVec (n+1)) : ℚ :=
  let a := x (Fin.last n)
  let b := y (Fin.last n)
  let z := hscale b x - hscale a y
  (hdProd z z : ℚ) / ((a*b : ℤ) : ℚ)^2

/-- First pair with greatest squared length in increasing index order. -/
def longest (s : Simplex (n+1)) : Fin (n+1) × Fin (n+1) :=
  let pairs := (List.finRange (n+1)).flatMap fun i =>
    ((List.finRange (n+1)).filter (fun j => decide (i < j))).map fun j => (i,j)
  let dist := fun ij : Fin (n+1) × Fin (n+1) => edgeLen (s ij.1) (s ij.2)
  pairs.foldl (fun i j => if dist i < dist j then j else i) (pairs.headD (0,0))

/-- Two children obtained by replacing one endpoint apiece by the exact affine midpoint. -/
def splitEdge (s : Simplex (n+1)) (i j : Fin (n+1)) :=
  let m := primH (hscale (s j (Fin.last n)) (s i) + hscale (s i (Fin.last n)) (s j))
  (Function.update s i m, Function.update s j m)

-- part Barycentric
/-- A nonnegative linear combination of the homogeneous vertices. -/
def represents (s : Simplex n) (x : Vec n) :=
  ∃ w : Vec n, (∀ j, 0 ≤ w j) ∧ ∀ i, x i = ∑ j, w j * (s j i : ℝ)
/-- Every homogeneous denominator is positive. -/
def positiveLast (s : Simplex (n+1)) : Prop := ∀ i, 0 < s i (Fin.last n)
/-- Real evaluation of an integral linear form. -/
def onForm (f : HVec n) (x : Vec n) : ℝ := ∑ i, (f i : ℝ) * x i

-- part SimplexTargets
/-- A full-dimensional closed clipping region must be covered by its cones.
Strict interior is tested relative to nonzero cutting planes. -/
def Claim.cones : Prop :=
  ∀ d (planes : List (HVec (d+1))),
    (∃ z : Vec (d+1), z (Fin.last d) = 1 ∧ (∀ i : Fin d, 0 < z i.castSucc ∧ z i.castSucc < 1) ∧
      ∀ f ∈ planes, f ≠ 0 → 0 < onForm f z) →
    ∀ x : Vec (d+1), x (Fin.last d) = 1 → (∀ i : Fin d, x i.castSucc ∈ Set.Icc (0 : ℝ) 1) →
    (∀ f ∈ planes, 0 ≤ onForm f x) →
      ∃ cell, clipAll (startCube d) planes = some cell ∧
        ∃ s ∈ StatePeaks.cones cell, positiveLast s ∧ represents s x

/-- Both closed children of every legal edge split are needed. -/
def Claim.simplexSplit : Prop :=
  ∀ d (s : Simplex (d+1)), positiveLast s → ∀ i j, i ≠ j →
    let (l,r) := splitEdge s i j
    positiveLast l ∧ positiveLast r ∧ ∀ x, represents s x ↔ represents l x ∨ represents r x

-- part Sparse
/-- Explicit exponent vectors avoid any base-16 encoding or carry premise.
Coefficients stay integral even at rational vertices and edge midpoints. -/
abbrev Expn (n : ℕ) := Fin n → ℕ
/-- A monomial exponent vector and an integer coefficient. -/
abbrev TermZ (n : ℕ) := Expn n × ℤ
/-- Sparse integer polynomial in n variables, with omitted coefficients zero. -/
structure SP (n : ℕ) where
  terms : List (TermZ n)

/-- Compare all exponents in two monomials. -/
def samePower (a b : Expn n) := List.ofFn a == List.ofFn b
/-- Compare explicit exponent lists once per term and combine neighbouring
equal exponents after sorting. Re-tabulation avoids nested functions. -/
def gather (done : List (List ℕ × ℤ)) (a : List ℕ × ℤ) :=
  match done with
  | [] => [a]
  | b :: bs => if a.1 == b.1 then (a.1,a.2+b.2) :: bs else a :: done

/-- Sort, add coefficients of each monomial and discard zero totals. -/
def collectTerms (l : List (TermZ n)) : SP n :=
  let terms := (l.filter fun a => a.2 != 0).map fun a => (List.ofFn a.1,a.2)
  let sorted := terms.mergeSort (fun a b => !b.1.lex a.1)
  let done := (sorted.foldl gather []).filter fun a => a.2 != 0
  ⟨done.map fun a => ((fun i => a.1[i.val]?.getD 0),a.2)⟩

/-- Constant integer polynomial. -/
def SP.const (k : ℤ) : SP n := ⟨[(0,k)]⟩
/-- Coordinate indeterminate. -/
def SP.coord (i : Fin n) : SP n := ⟨[(fun j => if i = j then 1 else 0,1)]⟩
/-- Integer scalar multiplication before any further collection. -/
def SP.byInt (k : ℤ) (p : SP n) : SP n := ⟨p.terms.map fun a => (a.1,k*a.2)⟩

/-- Numerals denote the corresponding constant integer polynomials. -/
instance (n m : ℕ) : OfNat (SP n) m := ⟨SP.const m⟩
/-- Add by collecting the concatenated term lists. -/
instance (n : ℕ) : Add (SP n) := ⟨fun p q => collectTerms (p.terms ++ q.terms)⟩
/-- Negate each coefficient, preserving the exponents. -/
instance (n : ℕ) : Neg (SP n) := ⟨SP.byInt (-1)⟩
/-- Subtract by adding the polynomial with all signs reversed. -/
instance (n : ℕ) : Sub (SP n) := ⟨fun p q => p + -q⟩
/-- Multiply by distributing over pairs of terms and collecting equal exponent sums. -/
instance (n : ℕ) : Mul (SP n) :=
  ⟨fun p q => collectTerms <| p.terms.flatMap fun a =>
    q.terms.map fun b => (a.1+b.1,a.2*b.2)⟩

/-- Total coefficient at the supplied exponent vector. -/
def SP.coeff (p : SP n) (e : Expn n) :=
  (p.terms.map fun a => if samePower a.1 e then a.2 else 0).sum
/-- Test every stored coefficient for nonnegativity. -/
def SP.nonneg (p : SP n) : Bool := p.terms.all fun a => decide (0 ≤ a.2)
/-- Check homogeneity of degree four on every stored term. -/
def SP.fourth (p : SP n) : Bool := p.terms.all fun a => (List.ofFn a.1).sum == 4
/-- Ordinary evaluation in real coordinates. -/
def SP.value (p : SP n) (x : Vec n) : ℝ :=
  (p.terms.map fun a => (a.2 : ℝ) * ∏ i, x i ^ (a.1 i)).sum

/-- Substitute the nonnegative combination of vertices in a linear form. -/
def linearSP (s : Simplex n) (f : HVec n) : SP n :=
  collectTerms ((List.finRange n).map fun j => ((fun i => if i = j then 1 else 0),hdProd f (s j)))

/-- Coordinate linear form after substituting homogeneous vertices. -/
def inputs (s : Simplex n) (i : Fin n) := linearSP s (atom i)

-- part Bernstein
/-- Replace one variable by X/(X+Y) and clear its denominator, with an
implicit complementary exponent on Y. Recompute the degree after each axis. -/
def SP.bernsteinStep (p : SP n) (j : Fin n) : SP n :=
  let d := p.terms.foldl (fun k a => max k (a.1 j)) 0
  collectTerms (p.terms.flatMap fun a =>
    (List.range (d-a.1 j+1)).map fun i =>
      (Function.update a.1 j (a.1 j+i),a.2*(Nat.choose (d-a.1 j) i : ℤ)))

/-- Test all coefficients after the successive unit-cube substitutions. -/
def SP.cubeCheck (p : SP n) : Bool :=
  ((List.finRange n).foldl SP.bernsteinStep p).nonneg

-- part SparseTargets
/-- The expansion and coefficient tests have real semantics. -/
def Claim.sparse : Prop :=
  ∀ d (p q : SP d) (x : Vec d),
    (p+q).value x = p.value x + q.value x ∧
    (p-q).value x = p.value x - q.value x ∧
    (p*q).value x = p.value x * q.value x ∧
    (∀ i, (SP.coord i).value x = x i) ∧
    (∀ k : ℤ, (SP.byInt k p).value x = k*p.value x) ∧
    (∀ (s : Simplex d) (f : HVec d), (linearSP s f).value x =
      ∑ j, x j * (hdProd f (s j) : ℝ)) ∧
    (p.nonneg = true → (∀ i, 0 ≤ x i) → 0 ≤ p.value x) ∧
    (p.cubeCheck = true → (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → 0 ≤ p.value x)

-- part PivotCases
/-- Rows of the table for (C.3), in printed order. -/
inductive PivotCase
  | onePlusL | oneMinusL | twoPlusS | twoPlusL | twoMinusL | twoMinusS
  deriving DecidableEq, Repr

/-- The ambiguous row is the first row in the ordered coordinates. -/
def PivotCase.first : PivotCase → Bool
  | .onePlusL | .oneMinusL => true
  | _ => false
/-- The signed projection is in the positive case. -/
def PivotCase.plus : PivotCase → Bool
  | .onePlusL | .twoPlusS | .twoPlusL => true
  | _ => false
/-- The ambiguity magnitudes have a at most b. -/
def PivotCase.small : PivotCase → Bool
  | .twoPlusS | .twoMinusS => true
  | _ => false

/-- Endpoint kind for the affine line in the p,k rectangle, including the split at k = 0. -/
inductive Boundary
  | zero | one | right | left | center
  deriving DecidableEq, Repr

/-- Sign of the projection r, boundary type and retained side of k = 0. -/
structure EndCase where
  sig : ℤ
  kind : Boundary
  side : ℤ
  deriving DecidableEq, Repr

/-- All signed endpoint types needed by this row of the clipped-ratio table. -/
def endpoints (c : PivotCase) : List EndCase :=
  ([-1,1] : List ℤ).flatMap fun s =>
    let one := if c = .twoMinusS then [EndCase.mk s .one 1,⟨s,.one,-1⟩] else [⟨s,.one,0⟩]
    [⟨s,.zero,-1⟩] ++ one ++ [⟨s,.right,1⟩,⟨s,.left,-1⟩] ++
      if c = .twoMinusS then [⟨s,.center,-1⟩,⟨s,.center,1⟩] else []

/-- Endpoint choice for one matrix entry or disturbance coordinate. -/
def cornerBit (j k : ℕ) : ℤ := if j.testBit k then 1 else -1

-- part PivotRegions
/-- Linear restrictions on a,b,u at the chosen order and affine endpoint. -/
def pivotHalfspaces (c : PivotCase) (e : EndCase) : List (HVec 4) :=
  let a : HVec 4 := atom 0
  let b : HVec 4 := atom 1
  let u : HVec 4 := atom 2
  let r := hscale e.sig u
  let slab := fun f => [u-hscale e.sig f, hscale e.sig f]
  (if c.small then b-a else a-b) :: match e.kind with
    | .zero => [b-a]
    | .one => [a+b-r,b+r-a] ++ if e.side = 0 then [] else [hscale e.side (r-a)]
    | .right => slab (a+b)
    | .left => slab (a-b)
    | .center => slab a

/-- Full-dimensional tetrahedra of the clipped endpoint region. -/
def pivotRoots (c : PivotCase) (e : EndCase) : List (Simplex 4) :=
  ((clipAll (startCube 3) (pivotHalfspaces c e)).map cones).getD []

-- part PivotPoly
/-- Four times (C.3) times b or u, then homogenized to degree four. -/
def pivotForm (c : PivotCase) (ep : EndCase) (z : Fin 4 → SP 4) (j : Fin 64) : SP 4 :=
  let a := z 0
  let b := z 1
  let u := z 2
  let t := z 3
  let r := SP.byInt ep.sig u
  let (den,p,k) := match ep.kind with
    | .zero => (b,0,-a)
    | .one => (b,b,r-a)
    | .right => (u,SP.byInt ep.sig (a+b),u)
    | .left => (u,SP.byInt ep.sig (a-b),-u)
    | .center => (u,SP.byInt ep.sig a,0)
  let sg := fun k => cornerBit j.val k
  let atEnd := fun k => SP.byInt (sg k)
  let h := if c = .twoMinusS then (if sg 5 < 0 then b-a else t)
           else atEnd 5 (if c.first then t-a else t)
  let m := if c = .twoMinusS ∧ 0 < sg 4 * ep.side then 0
           else atEnd 4 (if c.first then t-b else t)
  let w := if c = .twoMinusS then (if 0 < sg 1 then 0 else -t)
           else atEnd 1 (if c.first then t-u else t)
  let e := atEnd 3 (if c.first then t else t-a)
  let f := atEnd 2 (if c.first then t else t-b)
  let y := atEnd 0 (if c.first then t else t-u)
  let cost₀ := 2*t-(if c.first then b else a)
  let L := (h*f-m*e)*r+(a*f-b*e)*w+(b*h-a*m)*y
  let θ := h*den+m*k+w*p
  let slope := (f-cost₀)*den-m*k-w*p
  let ps := a*θ+b*(e*den+f*k+y*p)
  let margin := 2*t*t*t+(if c.plus then L else -L)
  let gap := 4*margin*den-2*slope*t*t
  match c with
  | .onePlusL => gap-t*ps
  | .oneMinusL => gap
  | .twoPlusS | .twoPlusL => gap-2*t*ps
  | .twoMinusL => gap-b*(t-u)*(t*den+θ)
  | .twoMinusS => if 0 < ep.side then gap+2*(t-b)*ps else gap

/-- Check quartic homogeneity and coefficient signs, otherwise split the longest edge. -/
def pivotNode (c : PivotCase) (ep : EndCase) (j : Fin 64) (s : Simplex 4) :
    Decision (Simplex 4) :=
  let p := pivotForm c ep (inputs s) j
  if !p.fourth then .fail
  else if p.nonneg then .close
  else
    let (i,k) := longest s
    let (l,r) := splitEdge s i k
    if i = k then .fail else .branch l r

-- part PivotCheck
/-- Every sign of r, every side of a split endpoint and all 64 row/noise corners. -/
def Claim.pivotTrees : Prop :=
  ∀ c, ∀ ep ∈ endpoints c, ∀ s ∈ pivotRoots c ep, ∀ j,
    verifyTree (pivotNode c ep j) 4 s = true

-- part PositivePoly
/-- C.3. Four independent unit variables ξ,b,H₀,R. The long case uses
the second branch only for the fourth endpoint. -/
structure PlusKey where
  short : Bool
  branch : Bool
  ePos : Bool
  mPos : Bool
  test : Fin 4
  deriving DecidableEq, Repr

/-- Keep all short tests and the second long branch only for test index three. -/
def PlusKey.used (k : PlusKey) : Bool := k.short || !k.branch || k.test == 3

/-- Cleared integer polynomial after substituting the selected positive projection endpoint. -/
def positiveForm (k : PlusKey) : SP 4 :=
  let x : SP 4 := SP.coord 0
  let b : SP 4 := SP.coord 1
  let H : SP 4 := SP.coord 2
  let R : SP 4 := SP.coord 3
  let (A,den) := if k.short then ((if k.branch then 1+x else x),2)
    else if k.test = 3 then ((if k.branch then 1+b*x else x),1+b) else (x,1)
  let a := b*A
  let F := H*R
  let h := (1-b)*den+(b*den-a)*H
  let f := den-(b*den-a)*F
  let m := if k.mPos then 1-b else b-1
  let e := if k.ePos then (1 : SP 4) else -1
  let P₀ := e*den*den-A*((2-b)*den-h)
  let Q₀ := (2-b)*den-f-A*m
  let B := b*(P₀+A*Q₀)
  let r₀ := if k.short then 2*a-b*den else A*(1+b)-den
  let r := ![-den,0,a,r₀] k.test
  let u := if k.test = 0 ∨ (k.test = 3 ∧ k.branch = false) then -r else r
  let cap := if k.short then
      (if k.test = 2 ∨ (k.test = 1 ∧ k.branch = false) then b*den-r else 2*(b*den-a))
    else (if k.test = 0 then 0 else b*den-r)
  2*den*den*den-(H-F)*cap*B-b*Q₀*den*den-(P₀*m-Q₀*f)*r-b*e*P₀*(den-u)

-- part PositiveCheck
/-- The 32 short and 20 long polynomials, including both signs at the fourth test. -/
def Claim.positiveTable : Prop :=
  ∀ k : PlusKey, k.used = true → (positiveForm k).cubeCheck = true

-- part Scalar
/-- The pair has already been signed to d ≥ 0. The ambiguous row i stays
in its original position so the controller's tie rule is unchanged. -/
structure Probe where
  i : Fin 2
  H : Plant 2
  d : Point
  z : Point
  w : Point

/-- First response from a zero command in the two-transition calculation. -/
def Probe.x (b : Probe) := b.H *ᵥ b.z + b.w
/-- Projection of x on the ambiguity row. -/
def Probe.s (b : Probe) := dotProduct b.d b.x
/-- Projection of the next uncontrolled normalized image. -/
def Probe.g (b : Probe) := dotProduct b.d (b.H *ᵥ b.x)
/-- Bounds on both first-transition candidates and the other normalized row. -/
def Probe.data (b : Probe) :=
  (∀ j, 0 ≤ b.d j ∧ |b.H b.i j| + b.d j ≤ 1 ∧ |b.H (other b.i) j| ≤ 1) ∧
  ‖b.w‖ ≤ 1 ∧ |b.w b.i| + |dotProduct b.d b.z| ≤ 1

/-- Sufficient signed scalar estimate (5.11) for a gain l. -/
def Probe.aim (b : Probe) (l : ℝ) :=
  |b.g-l*b.s| ≤ 2+(2-b.d (other b.i))*|b.s|

/-- Actual exit hypotheses when a large-radius switch is delayed by one step. -/
def Probe.exitData (b : Probe) (D : ℝ) :=
  b.data ∧ 2 ≤ D ∧ ‖b.z‖ ≤ D ∧ 1 < ‖b.x‖ ∧ ¬nowTest D b.z b.x ∧ |b.s| ≤ 1/D

/-- Successor after the scalar action with the supplied disturbance. -/
def Probe.second (b : Probe) (D l : ℝ) (w' : Point) :=
  D • (b.H *ᵥ b.x - l • b.x) + w'

/-- Both alternatives in the ambiguous row explain the second transition. -/
def Probe.survives (b : Probe) (D : ℝ) (w' : Point) :=
  ‖w'‖ ≤ 1 ∧ |w' b.i| + D*|b.s| ≤ 1

-- part ScalarTargets
/-- Lemma 5.3 and Lemma C.1. The clipped ratio uses the largest coordinate. -/
def Claim.ratio : Prop :=
  ∀ b : Probe, b.data →
    (|b.z b.i| ≤ 1 → b.aim 0) ∧
    (1 ≤ |b.z 0| → |b.z 1| ≤ |b.z 0| → |b.s| ≤ 1/2 → b.aim (clip (b.x 0/b.z 0)))

/-- Lemmas 5.4 and 5.5 with both surviving disturbances in the chosen row. -/
def Claim.gains : Prop :=
  ∀ (b : Probe) (D : ℝ),
    (b.data → 4/3 ≤ D → D ≤ 2 → waitTest D b.z b.x → |b.s| ≤ 1/D →
      ∀ w', b.survives D w' → |D*dotProduct b.d (b.second D 0 w')| ≤ P D-1) ∧
    (b.exitData D →
      let l := gain b.z b.x
      b.aim l ∧ ∀ w', b.survives D w' → |D*dotProduct b.d (b.second D l w')| ≤ P D-1)

/-- The scalar translation holds simultaneously for all consistent normalized rows. -/
def Claim.translated : Prop :=
  ∀ (D : ℝ) (z v : Point), 2 ≤ D → ‖z‖ ≤ D → 1 < ‖v‖ → ¬nowTest D z v →
    let c := translation z v
    (∀ i, dotProduct (c i) v = gain z v * v i) ∧
    (∀ i, ∀ f ∈ single z v i, f - c i ∈ box 2 1) ∧
    ∀ (H : Plant 2) (w : Point), fits (single z v) H → ‖w‖ ≤ 1 →
      ‖D • (H *ᵥ v - gain z v • v) + w‖ ≤ P D

-- part PivotDomain
/-- Generic continuous endpoint region with the last homogeneous coordinate set to one. -/
def pivotDomain (c : PivotCase) (ep : EndCase) (x : Vec 4) :=
  ep ∈ endpoints c ∧ x 3 = 1 ∧ x 0 ≠ x 1 ∧
  (∀ i : Fin 3, 0 < x i.castSucc ∧ x i.castSucc < 1) ∧
  ∀ f ∈ pivotHalfspaces c ep, 0 ≤ onForm f x

-- part PivotSoundTargets
/-- C.1 uses generic coefficients for the endpoint checks. A separate
strict-violation reduction carries the original closed data to this case. -/
def Claim.pivotEntry : Prop :=
  ∀ c ep x, pivotDomain c ep x →
    ∃ s ∈ pivotRoots c ep, positiveLast s ∧ represents s x

/-- Every closed endpoint simplex. The equality is the homogeneous substitution. -/
def Claim.pivotLocal : Prop :=
  ∀ c ep j (s : Simplex 4) w, (∀ i, 0 ≤ w i) →
    let x := fun i => ∑ l, w l * (s l i : ℝ)
    (pivotForm c ep SP.coord j).value x = (pivotForm c ep (inputs s) j).value w ∧
    (positiveLast s → verifyTree (pivotNode c ep j) 4 s = true →
      0 ≤ (pivotForm c ep SP.coord j).value x)

/-- Boundary perturbation, the analytic first case and reduction to the
affine endpoint tests including the two one-sided k = 0 choices. -/
def Claim.pivotReduction : Prop :=
  ∀ b : Probe, b.data → 1 ≤ |b.z 0| → |b.z 1| ≤ |b.z 0| → |b.s| ≤ 1/2 →
    ¬b.aim (clip (b.x 0/b.z 0)) →
      ∃ c ep x j, pivotDomain c ep x ∧ (pivotForm c ep SP.coord j).value x < 0

-- part PositiveSoundTargets
/-- C.2–C.4. Given both clipped endpoints, the negative projection is
excluded analytically. A positive projection failure reaches (C.10). -/
def Claim.positiveReduction : Prop :=
  ∀ (b : Probe) (D : ℝ), b.exitData D →
    (1 ≤ ‖b.z‖ → b.aim (clip (b.x (dominant b.z)/b.z (dominant b.z)))) →
    (|b.z b.i| ≤ 1 → b.aim 0) → ¬b.aim (gain b.z b.x) →
      ∃ (k : PlusKey) (x : Vec 4), k.used = true ∧ (k.short = true ↔ ‖b.z‖ ≤ 2) ∧
        (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (positiveForm k).value x < 0

-- part SectionKey
/-- The two immediate and two delayed domains in §D.3. -/
inductive ZoneFamily
  | capped | large | full | wide
  deriving DecidableEq, Repr

/-- These three choices encode (σ,e) = (+,+), (-,+), (-,-). -/
inductive Orientation
  | pp | mp | mm
  deriving DecidableEq, Repr

/-- Domain, row orientation, ratio order and index of the ambiguous row. -/
structure SecKey where
  family : ZoneFamily
  orientation : Orientation
  zone : Fin 3
  row : Fin 2
  deriving DecidableEq, Repr

/-- Sign multiplying v in the transfer between a,u,v. -/
def SecKey.σ (k : SecKey) : ℤ := if k.orientation = .pp then 1 else -1
/-- Sign of the first component of the normalized half-difference. -/
def SecKey.e (k : SecKey) : ℤ := if k.orientation = .mm then -1 else 1
/-- Sign of the second response relative to the first. -/
def SecKey.ε (k : SecKey) : ℤ := if k.zone = 2 then -1 else 1
/-- Sign used to express the absolute difference of the two ratios. -/
def SecKey.τ (k : SecKey) : ℤ := if k.zone = 0 then -1 else 1
/-- Factor two when a smaller row set may have shifted the midpoint, one otherwise. -/
def SecKey.ν (k : SecKey) : ℤ := if k.family = .wide then 2 else 1
/-- Positive σ and ratio order zero, requiring the extra subdivision in domain four. -/
def SecKey.special (k : SecKey) : Bool := k.orientation == .pp && k.zone == 0
/-- Availability of the alternate endpoint loss for the negative σ case of order two. -/
def SecKey.allowAlt (k : SecKey) : Bool := k.zone == 2 && decide (k.σ < 0)
/-- Allowed signed multiples of q used as endpoints for the projection variable s. -/
def SecKey.projections (k : SecKey) : List ℤ :=
  if k.zone = 0 ∧ k.σ < 0 then [0,-1]
  else if k.zone = 1 ∧ 0 < k.σ then [0,1]
  else if k.e ≠ k.ε then [0,k.e] else [0,1,-1]

-- part SectionBase
/-- Integral affine form in p,k,u,v with constant coefficient last. -/
abbrev LF := HVec 5
/-- Form extracting p. -/
def lp : LF := atom 0
/-- Form extracting k. -/
def lk : LF := atom 1
/-- Form extracting u. -/
def lu : LF := atom 2
/-- Form extracting v. -/
def lv : LF := atom 3
/-- Homogenizing coordinate, equal to one on the affine base. -/
def lc : LF := atom 4
/-- Affine form L equal to one plus k plus p. -/
def lSum := lc+lk+lp

/-- Lower and upper response endpoints and the limit entering the loss breakpoints. -/
structure RowRange where
  floor : LF
  cap : LF
  limit : LF

/-- Base inequalities, row ranges and the numerator and denominator of the lower ratio q/p. -/
structure SecBase where
  cuts : List LF
  ranges : Fin 2 → RowRange
  lower : ℤ × ℤ

/-- The four domains of D.3, with the two sides of h = p and the four
subranges of k-p. The lower pair (a,b) means q ≥ ap/b. -/
def sectionBases (z : SecKey) : List SecBase :=
  let a := hscale z.e (lu+hscale z.σ lv)
  let (h,limit) := match z.orientation with
    | .pp => (a,(0 : LF))
    | .mp => (lu,lv)
    | .mm => (lv,lu)
  let limits := fun j => if z.zone ≠ 0 ∧ j = z.row then limit else 0
  let cap := fun j => if j = z.row then lSum-hscale 2 h else lSum
  let init := [lk-lu,lp-lv,a,lc-a]
  let common := init ++ [lc-hscale 2 lp]
  let make := fun (rules : List LF) (q : ℤ × ℤ) =>
    SecBase.mk (common ++ rules) (fun j => ⟨0,cap j,limits j⟩) q
  let w := lk-lp
  match z.family with
  | .large =>
    let ranges := fun j => RowRange.mk (hscale 2 (lp+lc)-cap (1-j)) (cap j) (limits j)
    [⟨init ++ [lk-h,lc+lk-h-hscale 2 lp],ranges,(1,2)⟩]
  | .capped =>
    [true,false].map fun (high : Bool) =>
      let top := fun j => if high ∧ j = z.row then cap j else lSum-hscale 2 lp
      ⟨common ++ [lk+lp-lc,if high then h-lp else lp-h],
        fun j => ⟨0,top j,limits j⟩,(0,1)⟩
  | .full => [make [] (1,1)]
  | .wide =>
    if z.special then
      [make [hscale 4 w-hscale 3 lc,lc-hscale 4 lp] (1,1),
       make [hscale 3 lc-hscale 4 w,hscale 2 w-lc,hscale 2 lc-hscale 5 lp] (8,7),
       make [lc-hscale 2 w,hscale 4 w-lc,hscale 3 lc-hscale 8 lp] (4,3),
       make [lc-hscale 4 w,hscale 5 lc-hscale 16 lp] (8,5)]
    else [make [] (1,1)]

-- part SectionPieces
/-- One response endpoint and the affine values of 2pN, 2kμ and 2K. -/
structure Response where
  v : LF
  noise : LF
  mu : LF
  loss : LF

/-- Ordered base simplex, the two affine endpoint pairs and the lower bound on q/p. -/
structure SectionRoot where
  vertices : Simplex 5
  xx : Fin 2 → Response
  yy : Fin 2 → Response
  lower : ℤ × ℤ

/-- Possible changes of slope of the response descriptors, including endpoint caps. -/
def breakpoints (zone : Fin 3) (r : RowRange) : List LF :=
  let h := lSum-hscale 2 lk
  let p := lSum-hscale 2 lp
  let zeroes := [lc-lk-lp,lSum-hscale 2 lc]
  let cuts := if zone = 0 then [h,p] else (if zone = 1 then p else h) :: zeroes
  let b := hscale 2 lc-lSum
  uniqueBy sameH ([r.floor,r.cap] ++ cuts ++
    if sameH r.limit 0 then [] else [b,b+hscale 2 r.limit])

/-- Select affine formulas on an adjacent interval using an interior base point and interval
midpoint. -/
def descriptors (part : DomainCell 5) (zone : Fin 3) (lo hi limit : LF) : Fin 2 → Response :=
  let z := part.verts.foldl (· + ·) 0
  let middle := lo+hi
  let c := hscale 2 lSum-middle
  let le := fun f g : LF => hdProd (g-f) z ≥ 0
  let less := fun (a b f g : LF) => if le f g then a else b
  let values := fun x : LF =>
    let t := lSum-x
    let h := less (hscale 2 lc) (hscale 2 (lp+lk)) lc (lp+lk)
    let h := less h t (hscale 2 h) c
    let n₀ := less (hscale 2 lp) t (hscale 4 lp) c
    let m₀ := less (hscale 2 lk) t (hscale 4 lk) c
    let n₁ := if zone = 2 then h-m₀ else n₀
    let m₁ := if zone = 1 then h-n₀ else m₀
    let d := hscale 2 (lk+lp-lc)+middle
    let loss := if le d 0 then 0 else less (hscale 2 limit) (lk+lp-lc+x) (hscale 4 limit) d
    Response.mk x n₁ m₁ loss
  ![values lo,values hi]

/-- Every remaining breakpoint is constrained to one of the two outer
closed half-spaces, so a surviving pair must be adjacent. -/
def outsidePair (lo hi : LF) : List LF → DomainCell 5 → List (DomainCell 5)
  | [], c => [c]
  | f :: fs, c =>
    ((clipCell c (lo-f)).toList ++ (clipCell c (f-hi)).toList).flatMap (outsidePair lo hi fs)

/-- Refine the base and enumerate consecutive response breakpoints in one row. -/
def sectionPieces (s : DomainCell 5) (zone : Fin 3) (r : RowRange) :
    List (DomainCell 5 × (Fin 2 → Response)) :=
  let tests := breakpoints zone r
  (tests.filter fun lo => !sameH lo r.cap).flatMap fun lo =>
    ((clipCell s (lo-r.floor)).toList).flatMap fun t =>
      (tests.filter fun hi => !sameH hi r.floor && !sameH hi lo).flatMap fun hi =>
        ((clipAll t [r.cap-hi,hi-lo]).toList).flatMap fun u =>
          let rest := tests.filter fun f => !sameH f lo && !sameH f hi
          (outsidePair lo hi rest u).map fun v => (v, descriptors v zone lo hi r.limit)

/-- Simultaneous response subdivision of both rows, followed by coning each retained base. -/
def sectionRoots (z : SecKey) : List SectionRoot :=
  (sectionBases z).flatMap fun b =>
    ((clipAll (startCube 4) b.cuts).toList).flatMap fun c =>
      let halves := if z.zone = 0 then [(0 : LF)] else [lk+lp-lc,lc-lk-lp]
      halves.flatMap fun f =>
        (clipCell c f).toList.flatMap fun d =>
          (sectionPieces d z.zone (b.ranges 0)).flatMap fun (p,x) =>
            (sectionPieces p z.zone (b.ranges 1)).flatMap fun (u,y) =>
              (cones u).map fun v => ⟨v,x,y,b.lower⟩

-- part SectionPoly
/-- Polynomial in five nonnegative homogeneous vertex weights. -/
abbrev Poly5 := SP 5
/-- The constant, q and signed s terms of an expression affine in q and s. -/
structure LinearQ where
  base : Poly5
  dq : Poly5
  ds : Poly5

/-- Objective, absolute-value coefficient, transfer terms and allowed auxiliary inequalities. -/
structure Polarized where
  aim : LinearQ
  dr : Poly5
  transfer : Poly5
  step : Poly5
  extra : List LinearQ

/-- Add corresponding coefficients of two forms. -/
def LinearQ.plus (u v : LinearQ) : LinearQ := ⟨u.base+v.base,u.dq+v.dq,u.ds+v.ds⟩
/-- Add the two mixed terms in the quadratic interpolation in x. -/
def Polarized.plus (u v : Polarized) : Polarized :=
  ⟨u.aim.plus v.aim,u.dr+v.dr,u.transfer+v.transfer,u.step+v.step,
    List.zipWith LinearQ.plus u.extra v.extra⟩

/-- The four endpoint descriptors as polynomials in vertex weights. -/
structure EndpointPoly where
  x : Poly5
  noise : Poly5
  mu : Poly5
  loss : Poly5

/-- Substitute the current simplex into a response descriptor. -/
def atVertexForms (s : Simplex 5) (a : Response) : EndpointPoly :=
  ⟨linearSP s a.v,linearSP s a.noise,linearSP s a.mu,linearSP s a.loss⟩

/-- (D.10)–(D.13). The first x argument supplies n, μ and 2K. The last
one supplies the remaining x factors. The auxiliary list is domain-specific. -/
def polarize (z : SecKey) (alt : Bool) (s : Simplex 5)
    (first Y : EndpointPoly) (x : Poly5) : Polarized :=
  let a₀ := inputs s
  let p := a₀ 0
  let k := a₀ 1
  let u := a₀ 2
  let v := a₀ 3
  let t := a₀ 4
  let y := Y.x
  let a := SP.byInt z.e (u+SP.byInt z.σ v)
  let ka := if z.row = 0 then k*a else u*t
  let r := if z.row = 0 then first.loss else Y.loss
  let (dx,dy) := if alt then (r,(0 : Poly5)) else (0,r)
  let A₀ := SP.byInt (-z.e*z.τ*z.σ*z.ε) (v*y*t)
  let A₁ := SP.byInt (z.e*z.τ) (k*p)
  let B₀ := SP.byInt (-z.τ*z.σ) (v*x*t)
  let B₁ := SP.byInt z.τ (p*t)
  let (h₀,h₁) := if z.row = 0 then (A₀,A₁) else (B₀,B₁)
  let r₀ := (k*a*first.noise+u*t*Y.noise)*x+first.mu*A₀+Y.mu*B₀
  let r₁ := first.mu*A₁+Y.mu*B₁
  let d₀ := 2*ka*(v-dx)*x+2*(u-dy)*h₀
  let d₁ := 2*(u-dy)*h₁
  let c₀ := 4*k*p*t*t
  let c₁ := 2*p*(2*k*t-k*a-u*t)
  let m := SP.byInt z.ν
  let transfer := 2*p*(SP.byInt z.e (k*a*x)-SP.byInt z.ε (u*y*t))
  let extra : List LinearQ :=
    if z.family = .large then
      let gap := 2*(t+p)-x-y
      let head₀ := 2*p*t
      let head₁ := 2*p-x-y
      [⟨gap*t*t*t,0,0⟩,⟨head₀*t*t,head₁*t*t,0⟩,⟨head₀*k*p,head₁*k*p,0⟩]
    else if z.family = .wide ∧ z.special = false then
      let W := if z.row = 0 then first else Y
      let low := 4*p*u*t-(u*W.noise-SP.byInt (z.τ*z.σ) (v*W.mu))*x
      let slope := SP.byInt z.τ (p*W.mu)
      [⟨p*low+8*p*u*t*t,-4*u*t*t,-p*slope⟩,⟨low*t+8*p*u*t*t,0,-t*slope⟩]
    else []
  ⟨⟨m (c₀-r₀)+d₀,m c₁,d₁-m r₁⟩,SP.byInt (2*(2*z.ν-1)) (ka*p),
    transfer,-2*k*p*p,extra⟩

/-- Scan order is y, the two x endpoints then the sum of the cross terms,
the permitted sign of s and finally the lower and upper q endpoints. -/
def sectionForms (z : SecKey) (root : SectionRoot) (alt : Bool) (s : Simplex 5) :
    List (List Poly5) :=
  let X := fun i => atVertexForms s (root.xx i)
  let headers := [(SP.byInt root.lower.1 (inputs s 0),root.lower.2),(inputs s 4,(2 : ℤ))]
  (List.finRange 2).flatMap fun j =>
    let y := atVertexForms s (root.yy j)
    let f := fun a b => polarize z alt s (X a) y (X b).x
    [f 0 0,f 1 1,(f 0 1).plus (f 1 0)].flatMap fun p =>
      z.projections.flatMap fun ss =>
        headers.map fun (q,d) =>
          let sub := fun a : LinearQ => SP.byInt d a.base+q*(a.dq+SP.byInt ss a.ds)
          (sub p.aim + q * SP.byInt |ss| p.dr) ::
          (SP.byInt d p.transfer+SP.byInt ss (q*p.step)) :: p.extra.map sub

-- part SectionLeaf
/-- A single rational pair is reused across every row and every monomial.
Column 0 uses no auxiliary. Column 1 is reserved for the equality. -/
structure Multiplier where
  alternate : Bool
  column : ℕ
  dNum : ℤ
  dDen : ℤ
  zNum : ℤ
  zDen : ℤ
  deriving Repr, DecidableEq

/-- Clear the two denominators and check quartic degrees and all resulting coefficient signs. -/
def positiveCombination (m : Multiplier) (row : List Poly5) : Bool :=
  match row with
  | f :: g :: hs =>
    let h := if m.column = 0 then some (0 : Poly5) else hs[m.column-2]?
    match h with
    | none => false
    | some v =>
      let p := SP.byInt (m.dDen*m.zDen) f + SP.byInt (m.dNum*m.zDen) g +
        SP.byInt (m.zNum*m.dDen) v
      row.all SP.fourth && p.nonneg
  | _ => false

/-- Test one legal loss and multiplier pair against every endpoint polynomial of the simplex. -/
def sectionLeaf (z : SecKey) (root : SectionRoot) (s : Simplex 5) (m : Multiplier) : Bool :=
  let data := sectionForms z root m.alternate s
  (!m.alternate || z.allowAlt) && decide (0 < m.dDen ∧ 0 < m.zDen ∧ 0 ≤ m.zNum ∧
    m.column ≠ 1 ∧ (m.column = 0 → m.zNum = 0)) && !data.isEmpty &&
    data.all (positiveCombination m)

-- part SectionConflict
/-- First failed bound for G₁ = 0 in the last allowed loss test. -/
structure ConflictRow where
  power : Expn 5
  f : ℤ
  g : ℤ

/-- Coefficients for the test without an auxiliary, ordered from the last exponent first. -/
def conflictRows (r : List Poly5) : List ConflictRow :=
  match r with
  | f :: g :: _ =>
    let rev := fun a : Expn 5 => (List.ofFn a).reverse
    let exps := uniqueBy samePower ((f.terms ++ g.terms).map Prod.fst)
    (exps.mergeSort (fun a b => !(rev b).lex (rev a))).map fun e => ⟨e,f.coeff e,g.coeff e⟩
  | _ => []

/-- First negative constant constraint or incompatible rational bounds on the equality multiplier. -/
def firstConflict (rows : List ConflictRow) : List (Expn 5) := Id.run do
  let mut lower : Option (ℚ × Expn 5) := none
  let mut upper : Option (ℚ × Expn 5) := none
  for v in rows do
    if v.g = 0 then
      if v.f < 0 then return [v.power]
    else
      let d := -(v.f : ℚ)/(v.g : ℚ)
      if 0 < v.g then
        if lower.all (fun l => decide (l.1 < d)) then lower := some (d,v.power)
      else if upper.all (fun u => decide (d < u.1)) then upper := some (d,v.power)
      if let some (l,x) := lower then
        if let some (u,y) := upper then
          if u < l then return [x,y]
  return []

/-- Choose the extreme exponent differences or the prescribed fallback pair. -/
def conflictEdge (s : Simplex 5) (keys : List (Expn 5)) : Fin 5 × Fin 5 :=
  let idx := List.finRange 5
  let fallback := fun x : Expn 5 =>
    match idx.filter (fun i => x i != 0) with
    | i :: j :: _ => (i,j)
    | _ => longest s
  match keys with
  | [x,y] =>
    if samePower x y then fallback x else
      let d := fun i => (x i : ℤ) - y i
      (idx.foldl (fun i j => if d i < d j then j else i) 0,
       idx.foldl (fun i j => if d j < d i then j else i) 0)
  | [x] => fallback x
  | _ => longest s

/-- Recompute the conflict edge for domain one and the longest edge elsewhere. -/
def sectionEdge (z : SecKey) (root : SectionRoot) (s : Simplex 5) :=
  if z.family = .capped then
    let rows := (sectionForms z root z.allowAlt s).flatMap conflictRows
    conflictEdge s (firstConflict rows)
  else longest s

-- part SectionChecker
/-- Search results need not be trusted. A leaf carries one rational pair.
The split edge is recomputed from the current simplex and its domain. -/
inductive SectionWitness
  | leaf (values : Multiplier)
  | split (left right : SectionWitness)

/-- Check every leaf and both children of each split with a single root depth allowance. -/
def checkSection (z : SecKey) (root : SectionRoot) :
    ℕ → Simplex 5 → SectionWitness → Bool
  | _, s, .leaf m => sectionLeaf z root s m
  | 0, _, .split _ _ => false
  | depth+1, s, .split l r =>
    let (i,j) := sectionEdge z root s
    let (a,b) := splitEdge s i j
    i != j && checkSection z root depth a l && checkSection z root depth b r

-- part SectionChecks
/-- All 4 × 3 × 3 × 2 keys. A witness must be checked even when a multiplier
was obtained from the original search program. Depth eight permits a leaf only. -/
def Claim.sectionTrees : Prop :=
  ∀ z, (sectionRoots z).length > 0 ∧ ∀ root ∈ sectionRoots z,
    ∃ w, checkSection z root 8 root.vertices w = true

-- part SectionReal
/-- Real variables for D.2–D.4. Here u = kb, v = p|dZ|, p = 1/‖Z‖.
The first four are the base variables for coning. -/
structure SectionData where
  p : ℝ
  k : ℝ
  u : ℝ
  v : ℝ
  x : ℝ
  y : ℝ
  q : ℝ
  s : ℝ

/-- Homogeneous coordinates p,k,u,v,1 of a real point. -/
def SectionData.base (w : SectionData) : Vec 5 := ![w.p,w.k,w.u,w.v,1]
/-- First ambiguity magnitude from the signed transfer. -/
def SectionData.a (w : SectionData) (z : SecKey) := (z.e : ℝ)*(w.u+z.σ*w.v)
/-- Second ambiguity magnitude for k positive. -/
def SectionData.b (w : SectionData) := w.u/w.k
/-- Ambiguity magnitude in the column indexed by the chosen row. -/
def SectionData.α (w : SectionData) (z : SecKey) :=
  if z.row = 0 then w.a z else w.b
/-- Maximum of the three weighted ambiguity magnitudes. -/
def SectionData.h (w : SectionData) (z : SecKey) := max (w.a z) (max w.u w.v)
/-- Sum of the three section weights. -/
def SectionData.total (w : SectionData) := 1+w.k+w.p
/-- Absolute ratio difference multiplied by k/p. -/
def SectionData.η (w : SectionData) (z : SecKey) := |w.k*w.x-z.ε*w.y|/w.p
/-- Magnitude of the indicated scaled component of V. -/
def SectionData.response (w : SectionData) (i : Fin 2) := if i = 0 then w.x else w.y
/-- Basic response cap with both alternatives in the selected row. -/
def SectionData.top (w : SectionData) (z : SecKey) (i : Fin 2) :=
  if i = z.row then w.total-2*w.h z else w.total

/-- Values of 2pN, 2kμ, 2K respectively. These are the min/max definitions,
independent of the affine descriptors selected inside a cell. -/
def SecKey.atResponse (z : SecKey) (w : SectionData) (i : Fin 2) (r : ℝ) : Vec 3 :=
  let c := w.total-r
  let high := min (min 2 (2*(w.p+w.k))) c
  let m := min (2*w.k) c
  let n₀ := min (2*w.p) c
  let l := if z.σ < 0 ∧ z.zone ≠ 0 ∧ i = z.row then min w.u w.v else 0
  let loss := max 0 (min (2*l) (w.k+w.p-1+r))
  ![if z.zone = 2 then high-m else n₀, if z.zone = 1 then high-n₀ else m,loss]

/-- One-observation radius from the ordered ratios in (D.6). -/
def sectionRadius (z : SecKey) (w : SectionData) (i : Fin 2) :=
  let a := z.atResponse w i (w.response i)
  a 0*w.x/(2*w.p)+a 1*w.η z/(2*w.k)

/-- Lower bound for the nearer endpoint distance in (D.7) or (D.8). -/
def sectionLoss (z : SecKey) (w : SectionData) (alt : Bool) :=
  let r := z.atResponse w z.row (w.response z.row) 2
  if alt then (w.v-r)*w.x/w.p+w.b*w.η z else w.v*w.x/w.p+(w.b-r/w.k)*w.η z

/-- Left side of (D.2) with the indicated loss. -/
def sectionGap (z : SecKey) (w : SectionData) (alt : Bool) :=
  (z.ν : ℝ)*(2+(2-w.a z-w.b)*w.q-w.a z*sectionRadius z w 0-w.b*sectionRadius z w 1) +
    w.α z * (sectionLoss z w alt+(2*(z.ν : ℝ)-1)*|w.s|)

/-- The nonlinear transfer identity and the side conditions making G₁
nonpositive are retained when the response order is dropped in a coefficient test. -/
def sectionDomain (z : SecKey) (w : SectionData) : Prop :=
  let p := w.p
  let k := w.k
  let q := w.q
  let T := w.x+w.y
  p ∈ Set.Ioc (0 : ℝ) 1 ∧ k ∈ Set.Ioc (0 : ℝ) 1 ∧
  w.u ∈ Set.Icc 0 k ∧ w.v ∈ Set.Icc 0 p ∧ w.a z ∈ Set.Icc (0 : ℝ) 1 ∧
  (∀ i, w.response i ∈ Set.Icc 0 (w.top z i)) ∧
  (z.zone = 0 → k*w.x ≤ w.y) ∧ (z.zone = 1 → w.y ≤ k*w.x) ∧
  p*w.s = (z.e : ℝ)*w.a z*w.x-z.ε*w.b*w.y ∧ |w.s| ≤ q ∧ q ≤ 1/2 ∧
  match z.family with
  | .capped => p ≤ 1/2 ∧ 1 ≤ k+p ∧ max w.x w.y ≤ w.total-2*p
  | .large => p/2 ≤ q ∧ q ≤ p ∧ w.h z ≤ k ∧ 2*p ≤ 1+k-w.h z ∧
      2+2*p ≤ T ∧ 2*p ≤ q*(T-2*p)
  | .full => p ≤ q
  | .wide => p ≤ q ∧ 2+2/q < sectionRadius z w z.row

/-- At least one permitted loss gives a nonnegative gap. -/
def sectionGoal (z : SecKey) (w : SectionData) :=
  ∃ alt : Bool, (alt = true → z.allowAlt = true) ∧ 0 ≤ sectionGap z w alt

-- part SectionMatch
/-- Affine interpolation of the endpoints x and y with weight t on y. -/
def interp (t x y : ℝ) := (1-t)*x+t*y

/-- Containment in the response interval and correctness of all three affine formulas on it. -/
def responseOn (z : SecKey) (w : SectionData) (i : Fin 2) (r : Fin 2 → Response) : Prop :=
  let atBase := fun f => onForm f w.base
  let mix := fun (t : ℝ) (f : Response → LF) => interp t (atBase (f (r 0))) (atBase (f (r 1)))
  atBase (r 0).v ≤ w.response i ∧ w.response i ≤ atBase (r 1).v ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, z.atResponse w i (mix t Response.v) =
    ![mix t Response.noise,mix t Response.mu,mix t Response.loss]

/-- Base coverage, signs, q bound and both response intervals for this root. -/
def coveredSection (z : SecKey) (root : SectionRoot) (w : SectionData) : Prop :=
  positiveLast root.vertices ∧ represents root.vertices w.base ∧
  0 < root.lower.2 ∧ 0 ≤ root.lower.1 ∧ (root.lower.1 : ℝ)*w.p ≤ root.lower.2*w.q ∧
  (0 < w.s → (1 : ℤ) ∈ z.projections) ∧ (w.s < 0 → (-1 : ℤ) ∈ z.projections) ∧
  responseOn z w 0 root.xx ∧ responseOn z w 1 root.yy

-- part SectionSoundTargets
/-- Covers every real base and response, including ties, vanishing interval
lengths and the faces of cells removed by clipping. -/
def Claim.sectionEntry : Prop :=
  ∀ z w, sectionDomain z w →
    ∃ root ∈ sectionRoots z, coveredSection z root w

/-- D.4, interpolation on any child. The same multiplier pair must work
simultaneously for all signs, endpoints and monomials in this leaf. -/
def Claim.sectionLocal : Prop :=
  ∀ z root s m w, sectionDomain z w → coveredSection z root w →
    positiveLast s → represents s w.base → sectionLeaf z root s m = true →
      0 ≤ sectionGap z w m.alternate

/-- The split test and both children transfer the verified leaf inequality
to the initial simplex. No assumption on the source of the multipliers. -/
def Claim.sectionSound : Prop :=
  ∀ z root w, sectionDomain z w → coveredSection z root w →
    ∀ proof, checkSection z root 8 root.vertices proof = true → sectionGoal z w

/-- (D.2), first proved on k > 0. A separate limit is needed at k = 0. -/
def Claim.sectionPositive : Prop :=
  ∀ z w, sectionDomain z w → sectionGoal z w

-- part Pick
/-- Hypotheses of Lemma 5.7 after removing the known row translations. -/
def picked (D : ℝ) (Z V : Point) (E : Rows 2) : Prop :=
  2 ≤ D ∧ good 1 E ∧
  ((‖Z‖ ≤ D ∧ nowTest D Z V ∧ E = single Z V) ∨ (D ≤ ‖Z‖ ∧ selected D Z V E))

/-- Convert each normalized row set back to plant units after its known translation. -/
def physical (D : ℝ) (c : Fin 2 → Point) (E : Rows 2) : Rows 2 :=
  fun i => (fun f => D • (c i + f)) '' E i

/-- An ambiguity at a large switch, with row center f and half-difference d. -/
structure SwitchPair where
  D : ℝ
  Z : Point
  V : Point
  E : Rows 2
  i : Fin 2
  f : Point
  d : Point

/-- Selected normalized rows containing the pair with projection at most q in modulus. -/
def SwitchPair.valid (b : SwitchPair) :=
  picked b.D b.Z b.V b.E ∧ pairIn (b.E b.i) b.f b.d ∧ |dotProduct b.d b.V| ≤ 1/b.D

/-- Single-observation prediction radius at V for the named row. -/
def SwitchPair.R (b : SwitchPair) (j : Fin 2) := rad (evals (single b.Z b.V j) b.V)
/-- Actual deviation of the pair center from the selected prediction midpoint. -/
def SwitchPair.F (b : SwitchPair) := |dev b.E b.i b.f b.V|
/-- Distance to the nearer endpoint of the one-observation interval. -/
def SwitchPair.distance (b : SwitchPair) :=
  b.R b.i - |dev (single b.Z b.V) b.i b.f b.V|
/-- Use the factor two precisely for a strictly smaller selected row. -/
def SwitchPair.ν (b : SwitchPair) : ℝ :=
  if b.E b.i = single b.Z b.V b.i then 1 else 2

/-- Right side minus the two unadjusted radius terms in (D.1). -/
def SwitchPair.margin (b : SwitchPair) :=
  2+(2-oneNorm b.d)/b.D-|b.d 0| * b.R 0-|b.d 1| * b.R 1

/-- Left side of (D.2) using a supplied lower bound on endpoint distance. -/
def SwitchPair.gap (b : SwitchPair) (loss : ℝ) :=
  b.ν*b.margin+|b.d b.i| * (loss+(2*b.ν-1)*|dotProduct b.d b.V|)

/-- The sufficient inequality (D.1) with the actual deviation. -/
def SwitchPair.prediction (b : SwitchPair) :=
  0 ≤ b.margin+|b.d b.i| * (b.R b.i-b.F+|dotProduct b.d b.V|)

-- part PickTargets
/-- From the two endpoint distances in (D.2) to (D.1). -/
def Claim.firstLoss : Prop :=
  ∀ b : SwitchPair, b.valid →
    0 < ‖b.Z‖ ∧
    (b.ν = 2 → 2+2*b.D < b.R b.i) ∧
    (∀ loss, loss ≤ b.distance → 0 ≤ b.gap loss → b.prediction)

/-- (D.1) for every pair, with no restriction on a zero regressor coordinate. -/
def Claim.allSections : Prop :=
  ∀ b : SwitchPair, b.valid → b.prediction

/-- Lemma 5.7, normalization cancels a known translation for each row.
After the actual observation both prediction radii are bounded. -/
def Claim.sections : Prop :=
  ∀ D Z V E, picked D Z V E → ∀ c A w, fits (physical D c E) A → ‖w‖ ≤ 1 →
    let F := physical D c E
    let u := predict F V
    let W := A *ᵥ V + u + w
    let G := update F V (W-u)
    fits G A ∧ ∀ i, rad (evals (G i) W) ≤ P D-1

-- part SectionBack
/-- Lower bound on endpoint distance when the smaller regressor coordinate vanishes. -/
def zeroLoss (b : SwitchPair) :=
  let j := dominant b.Z
  |dotProduct b.d b.Z| * |b.V j|/‖b.Z‖ + |b.d (other j)| * |b.V (other j)|

/-- Gap with the larger loss used to pass to the k = 0 limit. -/
def relaxedGap (z : SecKey) (w : SectionData) :=
  (z.ν : ℝ)*(2+(2-w.a z-w.b)*w.q-w.a z*sectionRadius z w 0-w.b*sectionRadius z w 1) +
  w.α z * (w.v*w.x/w.p+w.b*w.η z+(2*(z.ν : ℝ)-1)*|w.s|)

-- part SectionBackTargets
/-- The signed permutation is reflected in the physical pair, both radii,
the magnitude of the projection and the permissible losses. -/
def Claim.toSection : Prop :=
  ∀ b : SwitchPair, b.valid →
    let j := dominant b.Z
    b.Z (other j) ≠ 0 →
    ∃ z w, sectionDomain z w ∧ (z.row = 0 ↔ b.i = j) ∧ (z.ν : ℝ) = b.ν ∧
      w.q = 1/b.D ∧ w.p = 1/‖b.Z‖ ∧ w.k = w.p*|b.Z (other j)| ∧
      w.x = w.p*|b.V j| ∧ w.y = w.p*|b.V (other j)| ∧
      w.a z = |b.d j| ∧ w.b = |b.d (other j)| ∧ w.v = w.p*|dotProduct b.d b.Z| ∧
      |w.s| = |dotProduct b.d b.V| ∧
      sectionRadius z w 0 = b.R j ∧ sectionRadius z w 1 = b.R (other j) ∧
      ∀ alt : Bool, (alt = true → z.allowAlt = true) →
        sectionLoss z w alt ≤ b.distance ∧ sectionGap z w alt = b.gap (sectionLoss z w alt)

/-- D.5. Only a delayed switch admits k = 0. The relaxed loss is an
upper bound for either tested loss and yields the required limit. -/
def Claim.sectionZero : Prop :=
  ∀ b : SwitchPair, b.valid →
    let j := dominant b.Z
    b.Z (other j) = 0 →
    let p := 1/‖b.Z‖
    b.D ≤ ‖b.Z‖ ∧ zeroLoss b ≤ b.distance ∧
    (∀ i, b.R i = p*|b.V j| * min 1 ((1+p-p*|b.V i|)/(2*p)) + |b.V (other j)|) ∧
    ∃ (z : ℕ → SecKey) (u : ℕ → SectionData),
      (∀ k, sectionDomain (z k) (u k) ∧ (u k).p = p ∧ (u k).q = 1/b.D ∧
        ∀ alt : Bool, (alt = true → (z k).allowAlt = true) →
          sectionGap (z k) (u k) alt ≤ relaxedGap (z k) (u k)) ∧
      Tendsto (fun k => (u k).k) atTop (𝓝 0) ∧
      Tendsto (fun k => relaxedGap (z k) (u k)) atTop (𝓝 (b.gap (zeroLoss b)))

-- part ActualSwitchTargets
/-- Lemmas 5.4 and 5.5 before selection, with the actual previous data.
The all-time statements allow a segment that never leaves the waiting phase. -/
def Claim.beforeSwitch : Prop :=
  ∀ r : Run, r.valid → ∀ j, let m := r.atTime j
    (r.large = false ∧ m.phase = .waiting) ∨ (r.large = true ∧ m.phase = .delayed) →
      let y := r.x (j+1)
      let E := update m.F (r.x j) (y-m.u)
      ‖y‖ ≤ P r.D ∧ fits E r.A ∧ ∀ i, rad (evals (E i) y) ≤ P r.D-1

/-- Lemma 5.7 applies to both records. The first new strip still fits,
so that no approximation of the next prediction interval is being used. -/
def Claim.largeSelection : Prop :=
  ∀ r : Run, r.valid → r.large = true → ∀ t, r.switch t →
    let m := r.atTime t
    let v := r.x t
    let y := r.x (t+1)
    (∃ E c, picked r.D (r.Z t) v E ∧ m.F = physical r.D c E) ∧
    fits m.F r.A ∧ m.u = predict m.F v ∧ ‖y‖ ≤ P r.D ∧
    (1 < ‖y‖ → (r.atTime (t+1)).F = update m.F v (y-m.u)) ∧
    (r.untilState t (t+2) → ‖r.x (t+2)‖ ≤ P r.D)

-- part Gaussian
/-- The Euclidean norm here belongs only to the auxiliary integral argument.
Plant states in the minimax problem still use the maximum norm. -/
abbrev Euclid (m : ℕ) := EuclideanSpace ℝ (Fin m)
/-- Standard Gaussian probability in orthonormal coordinates. -/
def normalLaw (m : ℕ) := ProbabilityTheory.stdGaussian (Euclid m)

/-- Gaussian measure of the fiber in the second factor at x. -/
def sectionMass {X : Type} {k : ℕ} (F : Set (X × Euclid k)) (x : X) :=
  (normalLaw k).real {z | (x,z) ∈ F}

-- part GaussianTargets
/-- The instance of Prékopa's theorem used for the preceding slabs in Lemma G.1. -/
def Claim.marginal : Prop :=
  ∀ k : ℕ, ∀ C : Set (ℝ × Euclid k), IsClosed C → Convex ℝ C →
    let f := sectionMass C
    (∀ x y t : ℝ, 0 < t → t < 1 →
      (f x)^(1-t) * (f y)^t ≤ f ((1-t)*x+t*y)) ∧
    ((∀ v ∈ C, -v ∈ C) →
      (∀ x : ℝ, f (-x) = f x) ∧ ∀ x y : ℝ, |x| ≤ |y| → f y ≤ f x)

/-- Lemma G.1. An isometry from orthonormal coordinates presents the subspace.
The zero-dimensional case has probability one. -/
def Claim.slabMass : Prop :=
  ∀ m N : ℕ, ∀ U : Euclid m →ₗᵢ[ℝ] Euclid N,
    Real.exp (-(m : ℝ)/17) ≤ (normalLaw m).real {q | ∀ i, |U q i| ≤ 2}

/-- Lemma G.2. The two factors have their own standard Gaussian probabilities. -/
def Claim.slice : Prop :=
  ∀ m k : ℕ, ∀ F : Set (Euclid m × Euclid k), IsCompact F →
    let V₀ := ((normalLaw m).prod (normalLaw k)).real F
    0 < V₀ → ∀ (U : Submodule ℝ (Euclid m)) (b : Euclid m) (p : ℕ),
      let l := Module.finrank ℝ U
      0 < p → Even p → p+2 ≤ l →
      ∃ q, 0 < sectionMass F q ∧
        Real.sqrt ((l : ℝ) / Real.exp 1) *
          (V₀ / sectionMass F q)^(1 / (p : ℝ)) ≤ ‖U.starProjection (q+b)‖

/-- Proposition 6.4. The completion has no disturbance between the first
and final choices. There is no integral of a policy or of its trajectories. -/
def Claim.gaussianCompletion : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ K : Policy n,
    ∃ (A : Plant n) (w : Noise n), fits (prior n D) A ∧ legal w ∧
      (∀ s, 1 ≤ s → s < n → w s = 0) ∧
      1 + Real.exp (-3*(n : ℝ)) * Real.sqrt n.factorial * D^n ≤ ‖state K A w 0 (n+1)‖

-- part Grouping
/-- Average on each of k consecutive groups of size floor(n/k). -/
def groupMean (k : ℕ) (x : Vec n) : Vec k := fun i =>
  let m := n / k
  (∑ r : Fin n, if r.val / m = i.val then x r else 0) / (m : ℝ)

/-- Repeat each group entry and assign zero to unused coordinates. -/
def replicateGroups {k : ℕ} (n : ℕ) (x : Vec k) : Vec n := fun r =>
  if h : r.val / (n/k) < k then x ⟨_,h⟩ else 0

/-- Constant blocks divided by the group size with zero entries outside the groups. -/
def groupPlant {k : ℕ} (n : ℕ) (B : Plant k) : Plant n := Matrix.of fun r s =>
  let m := n / k
  if h : r.val / m < k ∧ s.val / m < k then B ⟨_,h.1⟩ ⟨_,h.2⟩ / (m : ℝ) else 0

-- part GroupingTargets
/-- Lemma 6.5 at the policy level. The induced law is fixed before the
small matrix and the noise, even with unused coordinates in the lift. -/
def Claim.groupPolicy : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ K : Policy n,
    ∃ L : Policy k, ∀ (B : Plant k) (w : Noise k),
      fits (prior k (((n/k : ℕ) : ℝ)*D)) B → legal w →
      let A := groupPlant n B
      let v := fun t => replicateGroups n (w t)
      fits (prior n D) A ∧ legal v ∧ ∀ t : ℕ,
        path L B w 0 t = (path K A v 0 t).map (groupMean k) ∧
        L (path L B w 0 t) = groupMean k (K (path K A v 0 t)) ∧
        ‖state L B w 0 t‖ ≤ ‖state K A v 0 t‖

-- part Dated
/-- The paper's time-indexed family is equivalent on all nonempty lists. -/
abbrev Dated (n : ℕ) := (t : ℕ) → (Fin (t+1) → Vec n) → Vec n
/-- Restrict a list policy to the time-indexed history types. -/
def dated (K : Policy n) : Dated n := fun _ h => K (List.ofFn h)
/-- Read time from the length, assigning zero to the unused empty list. -/
def undated (U : Dated n) : Policy n
  | [] => 0
  | x :: xs => U xs.length (x::xs).get

-- part DatedTargets
/-- Controllers may use the entire history and the time, including off-path inputs. -/
def Claim.feedback : Prop :=
  ∀ n : ℕ, (∀ U : Dated n, dated (undated U) = U) ∧
    ∀ K : Policy n,
    (∀ h : List (Vec n), h ≠ [] → undated (dated K) h = K h) ∧
    ∀ (A : Plant n) (w : Noise n) (x : Vec n) (t : ℕ),
      path (undated (dated K)) A w x t = path K A w x t

-- part LimitsTargets
/-- The two different limit assertions in the proof of Theorem 7.1.
In the second the responses may vary to keep a tangent posterior. -/
def Claim.slabLimits : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ (F : Rows n) (x : Vec n)
    (Fs : ℕ → Rows n) (xs : ℕ → Vec n), good D F → (∀ j, good D (Fs j)) →
    rowLimit Fs F → Tendsto xs atTop (𝓝 x) →
    (∀ ys : ℕ → Vec n, (∀ j, ys j ∈ observations (Fs j) (xs j)) →
      ∃ (φ : ℕ → ℕ) (y : Vec n) (G : Rows n), StrictMono φ ∧
        Tendsto (ys ∘ φ) atTop (𝓝 y) ∧ y ∈ observations F x ∧
        rowLimit (fun j => update (Fs (φ j)) (xs (φ j)) (ys (φ j))) G ∧
        good D G ∧ (∀ i, G i ⊆ update F x y i)) ∧
    ∀ y ∈ observations F x, ∃ ys : ℕ → Vec n, Tendsto ys atTop (𝓝 y) ∧
      (∀ j, ys j ∈ observations (Fs j) (xs j)) ∧
      rowLimit (fun j => update (Fs j) (xs j) (ys j)) (update F x y)

/-- Finiteness for the information-state problem, without a bound on x. -/
def Claim.stateBound : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F → ∀ x : Vec n,
    (∃ A, fits F A) ∧ ENNReal.ofReal ‖x‖ ≤ allValue F x ∧
    ∃ K : Policy n, allCost F x K ≤ ENNReal.ofReal (max 1 ‖x‖ * poly n D)

-- part Permanent
/-- Scale only the finite policy. Stored observations, the test, and all
centering steps use the unscaled states and the unit disturbance bound. -/
def prefixScale (D : ℝ) (K : Policy n) :=
  let ρ := 1 + factor n / D
  if 1 < ‖K [0]‖ ∧ ‖K [0]‖ < ρ then ρ else 1

/-- Feed divided states to the finite policy and scale its command back up. -/
def scaled (D : ℝ) (K : Policy n) : Policy n := fun h =>
  let r₀ := prefixScale D K
  r₀ • K (h.map fun x => r₀⁻¹ • x)

-- part AxisSigns
/-- Apply a fixed diagonal signing to the state or action. -/
def signed (σ x : Vec n) : Vec n := fun i => σ i * x i
/-- Conjugate the original plant by the same signing on both sides. -/
def conjugate (σ : Vec n) (A : Plant n) : Plant n :=
  Matrix.of fun i j => σ i * A i j * σ j

-- part LocalSteps
/-- Current signed segment, posterior, command, crossing flag and permanent switch time. -/
structure LocalPlay (n : ℕ) where
  signs : Vec n
  xs : List (Vec n)
  F : Rows n
  u : Vec n
  crossed : Bool
  switchTime : Option ℕ

/-- Restart below threshold if allowed, otherwise retain all observations and test after crossing. -/
def localStep (D : ℝ) (K : Policy n) (m : LocalPlay n) (v : Vec n) : LocalPlay n :=
  let τ := factor n / D
  let u₀ := K [0]
  if m.crossed = false ∧ ‖u₀‖ ≤ 1 ∧ ‖v‖ < τ then
    let σ := fun i => sign (u₀ i) * sign (v i)
    let z := signed σ v
    ⟨σ, [0,z], update (prior n D) 0 (z-u₀), K [0,z], false, none⟩
  else
    let z := signed m.signs v
    let xs := m.xs ++ [z]
    let F := update m.F (lastState m.xs) (z-m.u)
    let stop := match m.switchTime with
      | some j => some j
      | none =>
        if m.crossed = true ∧ ready D (fun j => xs[j]?.getD 0) m.xs.length then
          some m.xs.length
        else none
    let act := if stop.isSome then onRows F predict z else scaled D K xs
    ⟨m.signs, xs, F, act, m.crossed || decide (τ ≤ ‖v‖), stop⟩

/-- Replay the segment updates starting at rest with the prescribed initial command. -/
def localPlay (D : ℝ) (K : Policy n) (h : List (Vec n)) :=
  (h.drop 1).foldl (localStep D K)
    ⟨fun _ => 1, [0], prior n D, scaled D K [0], false, none⟩

/-- All-time history policy of Theorem 7.2 with its local command returned to physical
coordinates. -/
def extend (D : ℝ) (K : Policy n) : Policy n := fun h =>
  let m := localPlay D K h
  signed m.signs m.u

/-- Signed-coordinate law for replay of a segment with or without a switch. -/
def localLaw (D : ℝ) (K : Policy n) : Option ℕ → Policy n
  | none => scaled D K
  | some s => switchAt D (scaled D K) s

-- part PermanentTargets
/-- Every retained segment, including an artificial first transition, has
one compatible conjugate of the actual plant and its own local policy. -/
def Claim.segmentReplay : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ D : ℝ, 0 < D → factor n / D ≤ 1 →
  ∀ (K : Policy n) (A : Plant n) (w : Noise n), fits (prior n D) A → legal w → ∀ t,
    let h := path (extend D K) A w 0 t
    let m := localPlay D K h
    let L := localLaw D K m.switchTime
    let B := conjugate m.signs A
    (∀ i, |m.signs i| = 1) ∧ lastState m.xs = signed m.signs (lastState h) ∧
    m.u = L m.xs ∧ m.F = rowsAt (prior n D) L m.xs ∧ fits m.F B ∧
    (∃ v : Noise n, legal v ∧ path L B v 0 (m.xs.length-1) = m.xs) ∧
    ∀ s, m.switchTime = some s →
      let x := fun j : ℕ => m.xs[j]?.getD 0
      s < m.xs.length ∧ (∃ j < s, factor n / D ≤ ‖x j‖) ∧ ready D x s

/-- Step 2 of Theorem 7.2. Even if the construction changes the finite policy
early, the bound depends on it only via optimality and its first command. -/
def Claim.extension : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ᶠ D : ℝ in atTop,
  ∀ K : Policy n, through D K (horizon n) = V n (horizon n) D →
    peak D (extend D K) ≤ ENNReal.ofReal (prefixScale D K) * V n (horizon n) D

-- part CapLaw
/-- Norm truncated below at one, denoted R at a given time. -/
def magnitude (x : Vec n) := max 1 ‖x‖
/-- Cofactor constant J of §8.1. -/
def J₀ (n : ℕ) := 4 * ((n : ℝ)+1) * (n.factorial : ℝ)^2
/-- Twice J, giving the reset threshold K₀/D. -/
def K₀ (n : ℕ) := 2 * J₀ n
/-- Age-dependent prediction coefficients use the common prefactor α. -/
def capAlpha (n : ℕ) : ℝ :=
  let L := (n : ℝ)+1
  let B := (n.factorial : ℝ) * (L^n)^n
  max (8*n*B) (2*J₀ n*L^(n+2))
/-- Positive determinant threshold δ for normalized regressors. -/
def capDelta (n : ℕ) : ℝ :=
  min (1/(2*(1+n*K₀ n)*n.factorial)) (1/(4*((n : ℝ)+1)*n.factorial))

/-- Last n columns each divided by its own truncated magnitude, used only for full windows. -/
def normalized (x : ℕ → Vec n) (t : ℕ) : Plant n := Matrix.of fun i j =>
  let z := x (t+1-n+j.val)
  z i / magnitude z

/-- Missing initial columns would be zero. Only a full window can switch. -/
def largeMinor (x : ℕ → Vec n) (t : ℕ) :=
  n ≤ t+1 ∧ capDelta n ≤ |(normalized x t).det|

/-- First time meeting the normalized determinant threshold. -/
def hit (x : ℕ → Vec n) (s : ℕ) :=
  largeMinor x s ∧ ∀ j < s, ¬ largeMinor x j

/-- No index survives an intervening reset. A reset at t gives the empty set. -/
def available (D : ℝ) (x : ℕ → Vec n) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter fun j =>
    t ≤ j+n+1 ∧ ∀ l ∈ Finset.Icc j t, K₀ n/D < ‖x l‖

/-- Age-dependent box on active coefficients with zeros at all other indices. -/
def capOk (D : ℝ) (x : ℕ → Vec n) (t : ℕ) (a : ℕ → ℝ) :=
  (∀ j ∉ available D x t, a j = 0) ∧
  ∀ j ∈ available D x t, |a j| ≤ capAlpha n * D^(t-j)

/-- The primal minimization objective in (8.2). -/
def capCost (D : ℝ) (x : ℕ → Vec n) (t : ℕ) (a : ℕ → ℝ) :=
  let I := available D x t
  D * (∑ i, |x t i - ∑ j ∈ I, a j * x j i|) + ∑ j ∈ I, |a j|

/-- Evaluation minus the sum of positive-part penalties in the dual problem. -/
def capDual (D : ℝ) (x : ℕ → Vec n) (t : ℕ) (d : Vec n) :=
  dotProduct d (x t) -
    ∑ j ∈ available D x t, capAlpha n * D^(t-j) * max (|dotProduct d (x j)| - 1) 0

/-- Feasible coefficients minimizing the primal objective over all feasible choices. -/
def minimizesCap (D : ℝ) (x : ℕ → Vec n) (t : ℕ) (a : ℕ → ℝ) :=
  capOk D x t a ∧ ∀ b, capOk D x t b → capCost D x t a ≤ capCost D x t b

/-- Choose a minimizer of the observed problem with zero as a total default. -/
def takeCap (D : ℝ) (x : ℕ → Vec n) (t : ℕ) :=
  if h : ∃ a, minimizesCap D x t a then Classical.choose h else 0

/-- Construction 8.2. Only data available through time t enter the choice.
The predictions use the observation residuals from the actions actually taken. -/
def capped (n : ℕ) (D : ℝ) : Policy n := fromRule fun o z =>
  let t := o.length
  let x := fun j : ℕ => (o[j]?.map Observation.regressor).getD z
  if ∃ s ≤ t, largeMinor x s then onRows (posterior (prior n D) o) predict z
  else -∑ j ∈ available D x t, takeCap D x t j • (o[j]?.map Observation.residual).getD 0

-- part CapTargets
/-- Existence and duality for (8.2), also when there has just been a reset. -/
def Claim.capDuality : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ D : ℝ, 0 < D → ∀ (x : ℕ → Vec n) (t : ℕ),
    minimizesCap D x t (takeCap D x t) ∧
    IsGreatest {b : ℝ | ∃ d ∈ box n D, b = capDual D x t d} (capCost D x t (takeCap D x t))

/-- Lemma 8.3 and (8.3). A witness after the switch uses the whole history. -/
def Claim.cappedRows : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ D : ℝ, 1 ≤ D → ∀ (A : Plant n) (w : Noise n),
  fits (prior n D) A → legal w →
    let K := capped n D
    let x := state K A w 0
    ∀ t : ℕ,
      let R := magnitude (x (t+1))
      let F := rowsAt (prior n D) K (path K A w 0 t)
      R ≤ 1+n*D*‖x t‖ ∧ 1+n*D*‖x t‖ ≤ ((n : ℝ)+1)*D*magnitude (x t) ∧
      ∃ d : Vec n, ‖d‖ ≤ D ∧ dotProduct d (x t) = R-1 ∧
        (∀ j ∈ available D x t, |dotProduct d (x j)| ≤ 1 + R/(capAlpha n * D^(t-j))) ∧
        ((∃ s ≤ t, largeMinor x s) →
          (∀ j < t, |dotProduct d (x j)| ≤ 1) ∧
          ∃ i, ∃ f ∈ F i, ∃ g ∈ F i, ∃ r ∈ Set.Icc (0 : ℝ) 1, d = (r/2) • (f-g))

/-- Lemma 8.4 on any actual large window, with the starting regressor
not necessarily zero. The trigger is tested even at a reset. -/
def Claim.whereSwitch : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ᶠ D : ℝ in atTop, ∀ (A : Plant n) (w : Noise n),
  fits (prior n D) A → legal w →
    let K := capped n D
    let x := state K A w 0
    ∀ t, D^n ≤ magnitude (x (t+n+1)) →
      K (path K A w 0 t) = 0 ∧
      ∃ s, (s = t+n-1 ∨ s = t+n) ∧ hit x s ∧
        ∀ i, t ≤ i → i < s → ∀ j ∈ available D x i, t ≤ j

-- part Augment
/-- Matrix in (8.9) with bottom row d followed by the negative evaluation on z. -/
def bordered (A : Plant n) (w d z : Vec n) : Plant (n+1) := Matrix.of fun i j =>
  if hi : i.val < n then
    if hj : j.val < n then A ⟨_,hi⟩ ⟨_,hj⟩ else w ⟨_,hi⟩
  else if hj : j.val < n then d ⟨_,hj⟩ else -dotProduct d z

-- part AugmentTargets
/-- (8.9), uniform over plants feasible through the switch. Only in the
earlier case is the last state in this identity an auxiliary image. -/
def Claim.augmentedExpansion : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in atTop,
  ∀ (A : Plant n) (w : Noise n), fits (prior n D) A → legal w →
    let K := capped n D
    let x := state K A w 0
    ∀ t, D^n ≤ magnitude (x (t+n+1)) →
    ∀ s, (s = t+n-1 ∨ s = t+n) → hit x s →
    ∀ B : Plant n, fits (rowsAt (prior n D) K (path K A w 0 s)) B →
    ∀ d : Vec n, ‖d‖ ≤ D → (∀ j < n, |dotProduct d (x (t+j))| ≤ 1) →
      let w₀ := x (t+1) - K (path K A w 0 t) - B *ᵥ x t
      let last := if s = t+n then x (t+n) else B *ᵥ x (t+n-1)
      ‖w₀‖ ≤ 1 ∧
      |dotProduct d last - (-1)^n * (bordered B w₀ d (x t)).det| ≤ C * D^(n-1)

/-- Proposition 8.1 for the specified policy, uniformly over time. -/
def Claim.leadingPolicy : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in atTop,
    peak D (capped n D) ≤ ENNReal.ofReal (H (n+1)/2 * D^n + C*D^(n-1))

-- part FourTools
/-- For Lemma F.1 a finite generating set may be taken to be the vertices. -/
def levelSet (Q : Set (Vec n)) (l : Vec n →ₗ[ℝ] ℝ) (t : ℝ) :=
  {x ∈ Q | l x = t}
/-- All half-differences of two elements of a set. -/
def halfDiff (S : Set (Vec n)) :=
  {z | ∃ x ∈ S, ∃ y ∈ S, z = (1/2 : ℝ) • (x-y)}

-- part FourTargets
/-- Every point of the central section is a half-difference on the
translated section, including when the latter is a supporting face. -/
def Claim.offCenter : Prop :=
  ∀ n : ℕ, ∀ (V₀ : Finset (Vec n)) (l : Vec n →ₗ[ℝ] ℝ) (t : ℝ),
    let Q := convexHull ℝ (V₀ : Set (Vec n))
    (∀ v ∈ Q, -v ∈ Q) → (∀ v ∈ V₀, |t| ≤ |l v|) →
    halfDiff (levelSet Q l t) = levelSet Q l 0

/-- Appendix F, projected separation after the fourth observation.
The factor D is restored in the half-difference of rows. -/
def Claim.fourPair : Prop :=
  ∀ D : ℝ, 0 < D → ∀ K : Policy 4,
    ∃ (A : Plant 4) (w : Noise 4), fits (prior 4 D) A ∧ legal w ∧
      (let F := rowsAt (prior 4 D) K (path K A w 0 4)
       ∃ i, ∃ d ∈ halfDiff (F i), D + D^2 + D^3 + 16*D^4 ≤ |dotProduct d (state K A w 0 4)|)

-- part SignTargets
/-- The divisibility argument at the end of §8 complements the cube maximum. -/
def Claim.signDet : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ M : Plant k, (∀ i j, |M i j| = 1) →
    ∃ z : ℤ, M.det = 2^(k-1) * (z : ℝ)

/-- The sharpened three-dimensional order in the concluding paragraph of §8. -/
def Claim.threeRate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in atTop, gamma 3 D ≠ ⊤ ∧
    |(gamma 3 D).toReal - 8*D^3| ≤ C * D^2

-- part CornerTargets
/-- Proposition 2.1, restrictions at every signed corner and both row orders. -/
def Claim.cornerCommands : Prop :=
  ∀ D : ℝ, 0 < D → ∀ K : Policy 2, K [0] = 0 → through D K 3 = V 2 3 D →
    ∀ x : Point, (∀ i, |x i| = 1) →
      let u := K [0,x]
      (∃ a : ℝ, u = a • x) ∧
      ∀ (i : Fin 2) (σ : ℝ), |σ| = 1 →
        let y : Point := fun j => σ*x j*(if i = j then 1 else -(1+2*D))
        K [0,x,u+y] i = 0

/-- Planar part of Theorem 2.2, including the attaining three-step law.
The same pair bound works for one-observation sets at an immediate switch. -/
def Claim.thirdState : Prop :=
  ∀ D : ℝ, 0 ≤ D →
    through D (functional 2 D) 3 = ENNReal.ofReal (P D) ∧
    ∀ x v : Point, ‖x‖ ≤ 1 → populated (update (prior 2 D) x v) →
    ‖v‖ ≤ 1+2*D ∧ ∀ i, rad (evals (update (prior 2 D) x v i) v) ≤ P D-1

-- part Cross3
/-- Half of the ordinary cross product in the three augmented coordinates. -/
def halfCross (x y : Vec 3) : Vec 3 :=
  ![(x 1*y 2-x 2*y 1)/2,(x 2*y 0-x 0*y 2)/2,(x 0*y 1-x 1*y 0)/2]

-- part CrossTargets
/-- Lemma 3.1 with the two row alternatives and the signed final noise component. -/
def Claim.crossBound : Prop :=
  ∀ P₀ B U Q V₀ : Vec 3, 0 ≤ B 2 →
  P₀+B ∈ box 3 1 → P₀-B ∈ box 3 1 → U ∈ box 3 1 → Q ∈ box 3 1 → V₀ ∈ box 3 1 →
    let K := halfCross (P₀-U) B
    let L := halfCross (Q-V₀) B
    let T := dotProduct L U - dotProduct K Q + L 2*(P₀ 2 - B 2*U 2) - K 2*Q 2
    |T|+|K 0|+|K 1|+|L 0|+|L 1| ≤ 6

-- part RecordedTargets
/-- The bounded version of functional centering from rest retains every
prediction needed for the three-action block. No early switch is assumed. -/
def Claim.recorded : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∀ (A : Plant 2) (w : Noise 2), fits (prior 2 D) A → legal w →
    let K := online D recordStep
    let x := state K A w 0
    let F := fun j => readRows (memory D recordStep (path K A w 0 j)).files
    (∀ j ≤ 3, F j = rowsAt (prior 2 D) K (path K A w 0 j) ∧
      x j = state (functional 2 D) A w 0 j ∧ K (path K A w 0 j) =
        functional 2 D (path (functional 2 D) A w 0 j)) ∧
    ∀ j,
      let U := fun l i => convexHull ℝ (⋃ k ∈ Set.Icc (j+l) (j+2), F k i)
      centerBlock U (fun l => x (j+l)) A ∧ spanBound D (U 0)

-- part ToProbeTargets
/-- Every pair from a real pre-switch update instantiates the scalar estimates.
A restart permits a virtual zero regressor. The coordinates are signed once. -/
def Claim.toProbe : Prop :=
  ∀ r : Run, r.valid → ∀ j,
    let m := r.atTime j
    ((r.large = false ∧ m.phase = .waiting) ∨ (r.large = true ∧ m.phase = .delayed)) →
    let y := r.x (j+1)
    let E := update m.F (r.x j) (y-m.u)
    ∀ i, ∀ f ∈ E i, ∀ g ∈ E i, ∃ (ε : Point) (b : Probe) (w' : Point) (l : ℝ),
      signs ε ∧ b.i = i ∧ (b.z = signed ε (r.Z j) ∨ b.z = 0) ∧
      b.x = signed ε (r.x j) ∧ b.data ∧ |b.s| ≤ 1/r.D ∧ b.survives r.D w' ∧
      signed ε y = b.second r.D l w' ∧
      (r.large = false → waitTest r.D b.z b.x ∧ l = 0) ∧
      (r.large = true → b.exitData r.D ∧ l = gain b.z b.x) ∧
      |dotProduct (f-g) y|/2 = |r.D * dotProduct b.d (b.second r.D l w')|

-- part Interpolation
/-- Vanishing equality G₀ in (D.12). -/
def transferZero (z : SecKey) (w : SectionData) :=
  2*w.p*((z.e : ℝ)*w.k*w.a z*w.x-z.ε*w.u*w.y-w.k*w.p*w.s)

/-- Permitted nonpositive G₁ values in column order. Column 1 is reserved. -/
def sectionAux (z : SecKey) (w : SectionData) (col : ℕ) : Option ℝ :=
  let p := w.p
  let k := w.k
  let q := w.q
  let R := sectionRadius z w z.row
  let J := 2*p-q*(w.x+w.y-2*p)
  let extra : List ℝ :=
    if z.family = .large then [2+2*p-w.x-w.y,J,k*p*J]
    else if z.family = .wide ∧ z.special = false then
      [2*k*p^2*w.b*(2+4/p-2*q/p^2-R),2*k*p*w.b*(6-R)]
    else []
  if col = 0 then some 0 else if col = 1 then none else extra[col-2]?

-- part TransferTargets
/-- (D.10)–(D.13) on the actual domain, also when the ambiguity vanishes. -/
def Claim.transfer : Prop :=
  ∀ z w, sectionDomain z w →
    transferZero z w = 0 ∧
    w.p*w.a z*w.η z = (z.e : ℝ)*z.τ*(w.k*w.p*w.s-z.σ*z.ε*w.v*w.y) ∧
    w.p*w.b*w.η z = (z.τ : ℝ)*(w.p*w.s-z.σ*w.v*w.x) ∧
    ∀ col g, sectionAux z w col = some g → g ≤ 0

-- part InterpolationTargets
/-- Restore the same real point after interpolation in y,x, the sign of s,
and q. The auxiliary retrieved here must match the leaf's column. -/
def Claim.interpolate : Prop :=
  ∀ z root s m w, sectionDomain z w → coveredSection z root w →
    positiveLast s → represents s w.base → sectionLeaf z root s m = true →
    (m.alternate = true → z.allowAlt = true) ∧ 0 < m.dDen ∧ 0 < m.zDen ∧ 0 ≤ m.zNum ∧
    ∃ g, sectionAux z w m.column = some g ∧
      0 ≤ 2*w.k*w.p * sectionGap z w m.alternate +
        ((m.dNum : ℝ)/m.dDen) * transferZero z w + ((m.zNum : ℝ)/m.zDen) * g

-- part TwoEndTargets
/-- The rational operation in (B.14) bounds the whole real interval
and is sharp after capping. This includes a singleton and the kink itself. -/
def Claim.twoCandidates : Prop :=
  ∀ x y l g v c : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ l → l ≤ g → 0 ≤ v →
    IsGreatest ((fun z : ℝ => min (c : ℝ) (z*x+y/max 1 (z+v))) '' Set.Icc (l : ℝ) (g : ℝ))
      (twoEnds x y l g v c : ℝ)

-- part MeshPoint
/-- Enclose a nonnegative magnitude and use no negative lower endpoint. -/
def magIn (N : ℤ) (x : ZI) (u : ℝ) := 0 ≤ x.lo ∧ holdsI N x u

/-- The sign flag fixes relative orientation. Either overall sign is allowed. -/
def rayIn (N : ℤ) (v : Ray) (x : Point) :=
  onRay v.pos x ∧ magIn N v.x |x 0| ∧ magIn N v.y |x 1|

/-- The particular representative used for signed determinants and supports. -/
def directRay (N : ℤ) (v : Ray) (x : Point) := rayIn N v x ∧
  0 ≤ x 0 ∧ x 1 = (if v.pos then |x 1| else -|x 1|)

-- part MeshPointTargets
/-- Preservation through a simultaneous four-variable projection contraction. -/
def Claim.projectionCuts : Prop :=
  ∀ (N : ℤ) (p : Ray) (A B : ZI) (z : Point) (a b : ℝ) (r : ℤ),
  0 < N → rayIn N p z → magIn N A a → magIn N B b →
  (N : ℝ)*|dotProduct (planePair a b) z| ≤ r →
    holdsI N (projectionI N A B p r) |dotProduct (planePair a b) z| ∧
    ∃ t C E, contractI N p A B r = some (t,C,E) ∧
      rayIn N t z ∧ magIn N C a ∧ magIn N E b

/-- Both determinant conventions in (E.19), including a zero lower pivot. -/
def Claim.determinantCuts : Prop :=
  ∀ (N d : ℤ) (v z : Ray) (V₀ Z : Point) (A B : ZI) (a b : ℝ) (r g : ℤ),
    0 < N → (d = N ∨ d = 1) → directRay N v V₀ → directRay N z Z →
    magIn N A a → magIn N B b →
    (N : ℝ)*|dotProduct (planePair a b) V₀| ≤ r →
    (N : ℝ)*|dotProduct (planePair a b) Z| ≤ g →
    let det := crossI (N/d) v z
    holdsI (N*d) det (cross V₀ Z) ∧
    holdsI (N*d) (tightenI d v z A B r g det) (cross V₀ Z)

/-- Support intervals with both signs of the observation. The lower floor
on the terminal grid must be justified by the box at each application. -/
def Claim.measuredCuts : Prop :=
  ∀ (fine : Bool) (N : ℤ) (v z : Ray) (V₀ Z : Point) (det C : ZI)
    (c : ℝ) (A B e : ℤ), 0 < N → directRay N v V₀ → directRay N z Z →
    holdsI N C c → 0 ≤ A → 0 ≤ B → 0 ≤ e →
    let d := if fine then N else 1
    magIn (N*d) det |cross V₀ Z| →
    let a := (A : ℝ)/N
    let b := (B : ℝ)/N
    let h := (e : ℝ)/N
    (fine = false → a*|V₀ 0|+b*|V₀ 1| ≤ 50) →
    (sliced Z c a b h).Nonempty →
    holdsI N (measuredI fine N v z det C A B e) (supportAt V₀ Z c a b h) ∧
    (N : ℝ)*supportAt V₀ Z 0 a b h ≤ slabBound N d v z det.hi e A B

-- part MixPassTargets
/-- The endpoint substitution in the first acceptance test is made at
the true q before lowering it. The axial test uses a strictly positive b. -/
def Claim.mixAcceptance : Prop :=
  ∀ d p, mixDomain d p → ∀ (A B g : ZI) (f h r q : ℤ),
    let N := mScale
    magIn N A p.a → magIn N B p.b → A.hi ≤ N → B.hi ≤ N →
    magIn N g |dotProduct (planePair p.a p.b) p.z| → g.hi ≤ N →
    (N : ℝ)*p.F ≤ f → (N : ℝ)*p.G ≤ h →
    (r : ℝ) ≤ N*|dotProduct (planePair p.a p.b) p.v| →
    0 ≤ q → (q : ℝ) ≤ N*p.q → mixPass A B f h r q g = true → mixGoal p

-- part TermPassTargets
/-- The later decision includes the infeasibility tests 2F below s and G below zero. -/
def Claim.termAcceptance : Prop :=
  ∀ d h, termDomain d h → ∀ (A B : ZI) (f g s q : ℤ),
    let N := tScale
    magIn N A h.a → magIn N B h.b → A.hi ≤ N → B.hi ≤ N →
    (N : ℝ)*h.F ≤ f → (N : ℝ)*h.G ≤ g → (s : ℝ) ≤ N*h.s →
    0 ≤ q → (q : ℝ) ≤ N*h.q → termPass A B q s f g = true → termGoal h

/-- A strict violation remains after recomputing the projection cuts in
reverse order. No new upper supports are computed in this pass. -/
def Claim.reverse : Prop :=
  ∀ d h, termDomain d h → ¬termGoal h →
    ∀ (z v x : Ray) (A B q : ZI) (s f g q₂ h₁ m : ℤ),
    let N := tScale
    rayIn N z h.z → rayIn N v h.v → rayIn N x h.x →
    magIn N A h.a → magIn N B h.b → A.hi ≤ N → B.hi ≤ N →
    holdsI N q h.q → N/4 ≤ q.lo →
    (s : ℝ) ≤ N*h.s → (N : ℝ)*h.s ≤ q₂ → (N : ℝ)*h.r ≤ h₁ → (N : ℝ)*h.g ≤ m →
    (N : ℝ)*h.F ≤ f → (N : ℝ)*h.G ≤ g →
    ∃ c, reverseCuts z v x A B q s f g q₂ h₁ m = some c ∧
      inCell N c (termCoords h) ∧ subcell ![z.x,z.y,v.x,v.y,x.x,x.y,A,B,q] c
