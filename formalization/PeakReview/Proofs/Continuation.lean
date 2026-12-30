module

public import PeakReview.Proofs.Cost

/-! Bellman inequalities for the original game. Each continuation keeps its own fixed matrix. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {F : Rows n} {x y u : Vec n} {K : Policy n} {A : Plant n}
  {w : Noise n} {k : ℕ} {L : ℝ≥0∞}

/-- Command after a prefix of exactly one earlier state. -/
def after (K : Policy n) (x : Vec n) : Policy n := fun h => K (x :: h)

/-- At a successor, the residual is the first observed successor minus u. -/
def join (u : Vec n) (R : Vec n → Policy n) : Policy n
  | _ :: z :: l => R (z-u) (z::l)
  | _ => u

theorem path_cons {R : Policy n} {z : Vec n}
    (hz : A *ᵥ x + K [x] + w 0 = z)
    (hr : ∀ h, h.head? = some z → K (x::h) = R h) (t : ℕ) :
    path K A w x (t+1) = x :: path R A (fun i => w (i+1)) z t := by
  induction t with
  | zero => simp [path, hz]
  | succ t ih =>
    have he : ∀ h : List (Vec n), h ≠ [] → lastState (x::h) = lastState h := by
      rintro (_|⟨a,h⟩) hne
      · contradiction
      simp [lastState]
    rw [path, ih, hr _ (path_head _ _ _ _ _), he _ (path_ne _ _ _ _ _), path.eq_2 R]
    rfl

theorem state_cons {R : Policy n} {z : Vec n}
    (hz : A *ᵥ x + K [x] + w 0 = z)
    (hr : ∀ h, h.head? = some z → K (x::h) = R h) (t : ℕ) :
    state K A w x (t+1) = state R A (fun i => w (i+1)) z t := by
  rw [state, path_cons hz hr, state]
  have hn := path_ne R A (fun i => w (i+1)) z t
  cases e : path R A (fun i => w (i+1)) z t with
  | nil => exact (hn e).elim
  | cons => simp [lastState]

theorem continuation_le (F : Rows n) (x : Vec n) (K : Policy n) (k : ℕ) (y : Vec n) :
    cost (update F x y) (K [x] + y) (after K x) k ≤ cost F x K (k+1) := by
  apply cost_le
  intro A ha w hw t ht
  rw [fits_update] at ha
  let v : Noise n := fun j => Nat.casesOn j (y - A *ᵥ x) w
  have hv : legal v := by
    rintro (_|j)
    · exact ha.2
    · exact hw j
  have he : A *ᵥ x + K [x] + v 0 = K [x] + y := by
    change _ + (y - A *ᵥ x) = _
    abel
  have h := state_le_cost (x := x) (K := K) ha.1 hv (Nat.succ_le_succ ht)
  rw [state_cons (R := after K x) he (fun _ _ => rfl)] at h
  exact h

theorem worst_le_cost (F : Rows n) (x : Vec n) (K : Policy n) (k : ℕ) :
    worst k F x (K [x]) ≤ cost F x K (k+1) :=
  iSup_le fun y => (value_le_cost (after K x)).trans (continuation_le F x K k y.1)

theorem worst_le_cost_all (F : Rows n) (x : Vec n) (K : Policy n) (k : ℕ) :
    worst k F x (K [x]) ≤ allCost F x K :=
  (worst_le_cost F x K k).trans cost_le_all

theorem succ_le_worst (hy : y ∈ observations F x) :
    value (update F x y) (u+y) k ≤ worst k F x u :=
  le_iSup_of_le ⟨y,hy⟩ le_rfl

theorem joined_le {R : Vec n → Policy n}
    (hx : ENNReal.ofReal ‖x‖ ≤ L)
    (hr : ∀ y ∈ observations F x, cost (update F x y) (u+y) (R y) k ≤ L) :
    cost F x (join u R) (k+1) ≤ L := by
  apply cost_le
  intro A ha w hw t ht
  cases t with
  | zero => exact hx
  | succ t =>
    let y := A *ᵥ x + w 0
    have hy : y ∈ observations F x := obs_iff.mpr ⟨A,_,ha,hw 0,rfl⟩
    have hu : A *ᵥ x + join u R [x] + w 0 = u + y := by
      change A *ᵥ x + u + w 0 = u + (A *ᵥ x + w 0)
      abel
    have hj : ∀ h : List (Vec n), h.head? = some (u+y) → join u R (x::h) = R y h := by
      rintro (_|⟨z,l⟩) he
      · contradiction
      simp only [List.head?_cons, Option.some.injEq] at he
      subst z
      rw [join, add_sub_cancel_left]
    rw [state_cons hu hj]
    have hfit : fits (update F x y) A :=
      fits_update.mpr ⟨ha, by simpa [y] using hw 0⟩
    exact (state_le_cost hfit (w := fun j => w (j+1)) (fun _ => hw _) (Nat.le_of_succ_le_succ ht)).trans
      (hr _ hy)

theorem joined_all_le {R : Vec n → Policy n}
    (hx : ENNReal.ofReal ‖x‖ ≤ L)
    (hr : ∀ y ∈ observations F x, allCost (update F x y) (u+y) (R y) ≤ L) :
    allCost F x (join u R) ≤ L := by
  rw [allCost_eq]
  apply iSup_le
  intro t
  exact (cost_mono _ _ _ (Nat.le_succ t)).trans (joined_le hx
    (fun y hy => cost_le_all.trans (hr y hy)))

theorem dp_lower (hp : populated F) (k : ℕ) (x : Vec n) :
    max (ENNReal.ofReal ‖x‖) (⨅ u, worst k F x u) ≤ value F x (k+1) :=
  max_le (norm_le_value hp) (le_iInf fun K =>
    iInf_le_of_le (K [x]) (worst_le_cost _ _ K k))

theorem dp_upper (F : Rows n) (x u : Vec n) (k : ℕ)
    (h : ∀ y ∈ observations F x, ∃ K, cost (update F x y) (u+y) K k =
      value (update F x y) (u+y) k) :
    ∃ K : Policy n, K [x] = u ∧
      cost F x K (k+1) ≤ max (ENNReal.ofReal ‖x‖) (worst k F x u) := by
  choose! R hR using h
  exact ⟨join u R,rfl,joined_le (le_max_left _ _) (fun y hy =>
    (hR y hy).le.trans ((succ_le_worst hy).trans (le_max_right _ _)))⟩

