module

public import PeakReview.PlanarProof.Tangents
public import PeakReview.Proofs.NormalizedProof

/-! Sharper bounds on each determinant of two oppositely oriented rays.
For two unit sums the determinant is p+q-2pq, so its half-interval
is known as soon as the larger coordinate on each ray is specified. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Middle
open Mesh Mesh.Dual Mesh.Dual.Directions Mesh.Normal Quad

def extra (same m n : Bool) (p q d : Lin) : List Quad :=
  bif same then []
  else bif m == n then
    [line (o-2 • d),line (d-o+Directions.axis m p),line (d-o+Directions.axis n q)]
  else [line (2 • d-o),line (Directions.axis m p-d),line (Directions.axis n q-d)]

def side (same m n : Bool) (upper : Bool) (k : ℕ) :=
  bif same then k else bif (m == n) == upper then 16384 else k

def refineAt (c : Case) (upper : Bool) (b : ℕ → ℕ) (i : ℕ) :=
  match i with
  | 25 => side (c.plusV == c.plusZ) c.majorV c.majorZ upper (b 25)
  | 26 => side (c.plusX == c.plusZ) c.majorX c.majorZ upper (b 26)
  | 27 => side (c.plusX == c.plusV) c.majorX c.majorV upper (b 27)
  | n => b n

def sheet (c : Case) : Sheet where
  lo := refineAt c false (lo c)
  hi := refineAt c true (hi c)
  rows := rows c ++ Tangents.cuts c.later ++
    extra (c.plusV == c.plusZ) c.majorV c.majorZ v z c.D ++
    extra (c.plusX == c.plusZ) c.majorX c.majorZ x z c.E ++
    extra (c.plusX == c.plusV) c.majorX c.majorV x v c.Y

theorem max_hi (c : Case) (i : Fin 32) : (sheet c).hi i.val ≤ 5*scale := by
  have hh := max_coord c i
  dsimp only [sheet]
  unfold refineAt
  split
  all_goals first | exact hh | (unfold side; simp only [Bool.cond_eq_ite]; split_ifs <;> norm_num [hi,scale])

variable {e : Dual.Point} {d p q₀ : Lin}

theorem wide (ho : o.val e = 1) {same : Bool}
    (hp : 0 ≤ p.val e) (hp' : p.val e ≤ 1) (hq : 0 ≤ q₀.val e) (hq' : q₀.val e ≤ 1)
    (hd : d.val e = gap same (p.val e) (q₀.val e)) :
    let m := decide (1/2 ≤ p.val e)
    let n := decide (1/2 ≤ q₀.val e)
    Satisfies e (extra same m n p q₀ d) ∧
      ((same = false ∧ m = n) → d.val e ≤ 1/2) ∧
      ((same = false ∧ m ≠ n) → 1/2 ≤ d.val e) := by
  cases same
  · dsimp only
    by_cases hu : 1/2 ≤ p.val e <;> by_cases hv : 1/2 ≤ q₀.val e <;>
      simp [-one_div,extra,hu,hv,Directions.axis,okCons,okNil,Quad.val,l_add,l_sub,l_smul,ho,hd,gap]
    all_goals repeat' apply And.intro
    all_goals nlinarith
  simp [extra,okNil]

theorem sided {same m n : Bool} {r : ℝ} {l u : ℕ}
    (h : (l:ℝ) ≤ scale*r ∧ scale*r ≤ (u:ℝ))
    (hs : ((same = false ∧ m = n) → r ≤ 1/2) ∧ ((same = false ∧ m ≠ n) → 1/2 ≤ r)) :
    (side same m n false l : ℝ) ≤ scale*r ∧ scale*r ≤ (side same m n true u : ℝ) := by
  cases same <;> cases m <;> cases n <;> norm_num [scale,side] at h hs ⊢ <;>
    constructor <;> linarith

variable {i : Fin 32} {c t : Cell 9} {u : Mesh.E7.Last}

theorem entry (h : Small i c t u) :
    (sheet (scenario i c)).Fits (point i c u) ∧
    Satisfies (point i c u) (sheet (scenario i c)).rows := by
  have hD := wide rfl h.viewV.p0 h.viewV.p1 h.viewZ.p0 h.viewZ.p1
    (p := v) (q₀ := z) (e := point i c u) (d := (scenario i c).D)
    (same := (scenario i c).plusV == (scenario i c).plusZ) eval_D
  have hE := wide rfl h.viewX.p0 h.viewX.p1 h.viewZ.p0 h.viewZ.p1
    (p := x) (q₀ := z) (e := point i c u) (d := (scenario i c).E)
    (same := (scenario i c).plusX == (scenario i c).plusZ) eval_E
  have hY := wide rfl h.viewX.p0 h.viewX.p1 h.viewV.p0 h.viewV.p1
    (p := x) (q₀ := v) (e := point i c u) (d := (scenario i c).Y)
    (same := (scenario i c).plusX == (scenario i c).plusV) eval_Y
  have hp := proper_of_extent h.start_bounds
  constructor
  · intro j hj
    have hh := h.start_bounds j hj
    dsimp only [sheet]
    unfold refineAt
    split
    · have hd := hD.2
      rw [eval_D] at hd
      exact sided hh hd
    · have hd := hE.2
      rw [eval_E] at hd
      exact sided hh hd
    · have hd := hY.2
      rw [eval_Y] at hd
      exact sided hh hd
    exact hh
  simp only [sheet,okMore]
  exact ⟨⟨⟨⟨h.all_rows,Tangents.cuts_ok hp h.start_bounds h.ratio_rows⟩,hD.1⟩,hE.1⟩,hY.1⟩

end StatePeaks.Proof.PlanarProof.Middle
