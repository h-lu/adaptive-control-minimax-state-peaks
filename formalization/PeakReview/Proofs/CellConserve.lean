module

public import PeakReview.Proofs.RayCuts

/-! Lifting an enclosure-preserving contraction to a bisection step. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

theorem ray_of_cell (hp : onRay pos z) (hx : holdsI N X |z 0|)
    (hy : holdsI N Y |z 1|) (hl : 0 ≤ X.lo) (hr : 0 ≤ Y.lo) :
    rayIn N ⟨X,Y,pos⟩ z := ⟨hp,⟨hl,hx⟩,hr,hy⟩

theorem covered_self {x : Vec n} {b : Cell n} (hi : inCell N b x) : subcell b b :=
  induced hi (fun _ => sub.refl _)

theorem conserve {b : Cell (n+1)} {x : Vec (n+1)}
    (bad : Cell (n+1) → Prop) (w : Fin (n+1) → ℤ)
    (hi : inCell N b x) (h : ∀ c, subcell b c → inCell N c x → bad c) :
    match bisectI w b with
    | .close => False
    | .fail => True
    | .branch l r => bad l ∨ bad r := by
  unfold bisectI
  dsimp only
  split_ifs with hm
  · obtain ⟨hl,hr,hu⟩ := cut (covered_self hi) N _ _ hm
    exact ((hu x).mp hi).imp (h _ hl) (h _ hr)
  exact True.intro

