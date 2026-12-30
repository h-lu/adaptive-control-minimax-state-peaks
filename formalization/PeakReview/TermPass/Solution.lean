module

public import PeakReview.Proofs.Reverse

/-! Acceptance and preservation of the reverse pass at a strict later violation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The later decision includes the infeasibility tests 2F below s and G below zero. -/
theorem Target.termAcceptance :
  ∀ d h, termDomain d h → ∀ (A B : ZI) (f g s q : ℤ),
    let N := tScale
    magIn N A h.a → magIn N B h.b → A.hi ≤ N → B.hi ≤ N →
    (N : ℝ)*h.F ≤ f → (N : ℝ)*h.G ≤ g → (s : ℝ) ≤ N*h.s →
    0 ≤ q → (q : ℝ) ≤ N*h.q → termPass A B q s f g = true → termGoal h := by
  exact Proof.Mesh.termAcceptance

/-- A strict violation remains after recomputing the projection cuts in
reverse order. No new upper supports are computed in this pass. -/
theorem Target.reverse :
  ∀ d h, termDomain d h → ¬termGoal h →
    ∀ (z v x : Ray) (A B q : ZI) (s f g q₂ h₁ m : ℤ),
    let N := tScale
    rayIn N z h.z → rayIn N v h.v → rayIn N x h.x →
    magIn N A h.a → magIn N B h.b → A.hi ≤ N → B.hi ≤ N →
    holdsI N q h.q → N/4 ≤ q.lo →
    (s : ℝ) ≤ N*h.s → (N : ℝ)*h.s ≤ q₂ → (N : ℝ)*h.r ≤ h₁ → (N : ℝ)*h.g ≤ m →
    (N : ℝ)*h.F ≤ f → (N : ℝ)*h.G ≤ g →
    ∃ c, reverseCuts z v x A B q s f g q₂ h₁ m = some c ∧
      inCell N c (termCoords h) ∧ subcell ![z.x,z.y,v.x,v.y,x.x,x.y,A,B,q] c := by
  exact Proof.Mesh.reverse
