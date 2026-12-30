module

public import PeakReview.Proofs.HighPlan

/-! The count of iterations and the exact continuation after the loop. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

namespace High

variable {B : Box} {M N : ℚ}

theorem loop_done {a₁ a₂ : Box.PassState} (h₁ : B.iterate (none,B.M₀) = .yield a₁)
    (h₂ : B.iterate a₁ = .yield a₂) : B.loop = a₂ := by
  rw [Box.loop,Std.Legacy.Range.forIn_eq_forIn_range']
  change Id.run (forIn [0,1] (none,B.M₀) (fun _ a => pure (B.iterate a))) = a₂
  simp only [List.forIn_cons,List.forIn_nil,h₁,h₂,Id.run,Bind.bind,Pure.pure]

theorem accept_loop (ht : ¬Box.T < B.f*B.s+B.e*B.t) (hz : ¬(B.S < B.s ∨ B.H < B.t))
    (he : 1 ≤ 2*B.e ∧ 1 < B.s) (hl : B.loop = (none,M)) : B.accept = B.tail M := by
  rw [Box.accept,ite_eq_right ht,ite_eq_right hz,ite_eq_left he]
  dsimp (config := { instances := true }) only [Id.run,Bind.bind,Pure.pure,Id.instMonad,
    Box.loop,Box.iterate] at hl ⊢
  rw [hl]

theorem accept_base (ht : ¬Box.T < B.f*B.s+B.e*B.t) (hz : ¬(B.S < B.s ∨ B.H < B.t))
    (he : ¬(1 ≤ 2*B.e ∧ 1 < B.s)) : B.accept = B.tail B.M₀ := by
  rw [Box.accept,ite_eq_right ht,ite_eq_right hz,ite_eq_right he]
  rfl

