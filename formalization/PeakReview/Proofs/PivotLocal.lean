module

public import PeakReview.Proofs.Substitute
public import PeakReview.Proofs.SimplexEdge
public import PeakReview.Proofs.Tree

/-! A negative value would persist on a positive homogeneous child at every accepted pivot node. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

def bad (c : PivotCase) (ep : EndCase) (j : Fin 64) (x : Vec 4) (s : Simplex 4) :=
  positiveLast s ∧ represents s x ∧ (pivotForm c ep SP.coord j).value x < 0

theorem keeps (c : PivotCase) (ep : EndCase) (j : Fin 64) (x : Vec 4) :
    conserves (pivotNode c ep j) (bad c ep j x) := by
  rintro s ⟨hs,hr,hv⟩
  dsimp only [pivotNode]
  split_ifs with _ hc he
  · exact True.intro
  · obtain ⟨w,hw,hx⟩ := hr
    rw [funext hx,pivot_sub] at hv
    exact hv.not_ge (nonneg hc hw)
  · exact True.intro
  obtain ⟨hl,ht,hu⟩ := Poly.simplexSplit 3 s hs _ _ he
  exact ((hu x).mp hr).imp (fun h => ⟨hl,h,hv⟩) (fun h => ⟨ht,h,hv⟩)

theorem pivotLocal : Claim.pivotLocal := by
  intro c ep j s w hw x
  refine ⟨pivot_sub c ep j s w,?_⟩
  intro hs hc
  exact le_of_not_gt (fun h => Check.treeSound _ _ _ (keeps c ep j x) 4 s hc
    ⟨hs,⟨w,hw,fun _ => rfl⟩,h⟩)

