module

public import PeakReview.Proofs.LowPlan
public import PeakReview.Proofs.TwoBefore

/-! The original real point in a low-slope box and its two successive budgets. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

namespace Low

variable {B : Box}

structure Live (B : Box) (p : Trial) : Prop where
  sub : underBox (lowRoot B.ext) B.c
  inside : inQ B.c (lowPoint p)
  actual : lowCase B.ext p
  bad : 0 < p.excess

theorem Live.d (h : Live B p) : Data p := data h.actual.1
theorem Live.top (h : Live B p) : p.D ≤ B.D := (bounded h.actual).1
theorem Live.fall (h : Live B p) : Fall p B.q := (bounded h.actual).2.1
theorem Live.mrange (h : Live B p) : (B.m:ℝ) ≤ p.m ∧ p.m ≤ B.M := h.inside 0
theorem Live.nrange (h : Live B p) : (B.n:ℝ) ≤ p.nMag ∧ p.nMag ≤ B.N := h.inside 1
theorem Live.srange (h : Live B p) : (B.s₀:ℝ) ≤ p.s ∧ p.s ≤ B.S₀ := h.inside 2
theorem Live.trange (h : Live B p) : (B.t₀:ℝ) ≤ p.v ∧ p.v ≤ B.H₀ := h.inside 3
theorem Live.arange (h : Live B p) : (B.a:ℝ) ≤ p.a ∧ p.a ≤ B.A := h.inside 4

theorem Live.nonneg (h : Live B p) :
    (0:ℝ) ≤ B.m ∧ (0:ℝ) ≤ B.n ∧ (0:ℝ) ≤ B.s₀ ∧ (0:ℝ) ≤ B.t₀ ∧ 1/2 ≤ (B.a:ℝ) := by
  have h₀ := (h.sub 0).1
  have h₁ := (h.sub 1).1
  have h₂ := (h.sub 2).1
  have h₃ := (h.sub 3).1
  have h₄ := (h.sub 4).1
  have ha : (1:ℝ)/2 ≤ ((lowRoot B.ext 4).lo:ℝ) := by
    cases B.ext <;> norm_num [lowRoot,lowParams]
  refine ⟨?_,?_,?_,?_,ha.trans (Rat.cast_le.mpr h₄)⟩
  all_goals
    rw [Rat.cast_nonneg]
    first | exact h₀ | exact h₁ | exact h₂ | exact h₃

theorem Live.ap (h : Live B p) : (0:ℝ) < B.a := by linarith [h.nonneg.2.2.2.2]
theorem Live.Dp (h : Live B p) : (0:ℝ) < B.D := h.d.pos.trans_le h.top
theorem Live.up (h : Live B p) : 0 ≤ B.u := by
  have hd : 0 < B.D := Rat.cast_pos.mp h.Dp
  have hq : 0 < B.q := Rat.cast_pos.mp h.fall.pos
  unfold Box.u;positivity
theorem Live.vp (h : Live B p) : 0 ≤ B.v := by
  have hd : 0 < B.D := Rat.cast_pos.mp h.Dp
  have hq : 0 < B.q := Rat.cast_pos.mp h.fall.pos
  unfold Box.v;positivity

theorem constants (B : Box) : (B.q:ℝ) ≤ 1 ∧ (B.q:ℝ)*B.D ≤ 1 := by
  unfold Box.q Box.D
  cases B.ext <;> norm_num [lowParams]

theorem scale (B : Box) : (B.cap:ℝ) = P B.D := by
  unfold Box.cap Box.T P;push_cast;ring

theorem Live.old (h : Live B p) :
    e₀ p*(f₀ p+B.u) ≤ 1 ∧ h₀ p*(g₀ p+B.v) ≤ 1 := by
  unfold Box.u Box.v
  push_cast
  exact h.d.old_cost h.top (constants B).1 (constants B).2 h.mrange.1 h.nrange.1

theorem Live.g_upper (h : Live B p) : g₀ p ≤ B.G := by
  rw [Box.G]
  split
  next he =>
    have hd : 0 < (B.ξ:ℝ) := Rat.cast_pos.mpr he
    have hn := h.nrange.1.trans (h.d.caps h.top).2.2.2
    have he' : g₀ p*(B.ξ:ℝ) ≤ (1-g₀ p)*(B.R-B.n) := by
      unfold Box.ξ Box.R;push_cast;rw [scale]
      exact h.d.cut_G h.top h.arange.1 h.ap h.mrange.1 h.nrange.1
    have hb : (B.n:ℝ) ≤ B.R := by unfold Box.R;push_cast;rw [scale];exact hn
    push_cast
    rw [le_div_iff₀ (by linarith : 0 < (B.R:ℝ)-B.n+B.ξ)]
    linarith only [he']
  push_cast
  exact h.d.past1.2.2.1

