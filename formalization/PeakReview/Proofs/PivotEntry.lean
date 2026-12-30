module

public import PeakReview.Proofs.EndpointInterior
public import PeakReview.Proofs.PivotLocal

/-! Coverage and conditional nonnegativity for every generic pivot domain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Pivot
open Poly

variable {c : PivotCase} {ep : EndCase} {x : Vec 4} {a b u p k r : ℝ}

def pt (a b u : ℝ) : Vec 4 := ![a,b,u,1]

theorem inside (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hu : 0 < u ∧ u < 1) :
    ∀ i : Fin 3, 0 < pt a b u i.castSucc ∧ pt a b u i.castSucc < 1 := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  exact hu

theorem witness (h : pivotDomain c ep x) :
    ∃ z : Vec 4, z (Fin.last 3) = 1 ∧ (∀ i : Fin 3, 0 < z i.castSucc ∧ z i.castSucc < 1) ∧
      ∀ f ∈ pivotHalfspaces c ep, f ≠ 0 → 0 < onForm f z := by
  obtain ⟨he,_,hne,hx,hf⟩ := h
  obtain ⟨hc,ht⟩ := (equivalent (0 ≤ ·) c ep x).mp (fun f h => by rw [at_form];exact hf f h)
  have ha : 0 < x 0 ∧ x 0 < 1 := hx 0
  have hb : 0 < x 1 ∧ x 1 < 1 := hx 1
  have hu : 0 < x 2 ∧ x 2 < 1 := hx 2
  obtain ⟨v,hv,hh⟩ := test_open ha hb hu hne (signed he) ht
  let z := pt (x 0) (x 1) v
  have hl : region (0 < ·) c ep (z 0) (z 1) (z 2) := by
    refine ⟨?_,hh⟩
    change 0 < if c.small then x 1 - x 0 else x 0 - x 1
    exact hc.lt_of_ne (by split <;> exact Ne.symm (sub_ne_zero.mpr (by first | exact hne | exact hne.symm)))
  exact ⟨z,rfl,inside ha hb hv,fun f h _ => by rw [←at_form];exact (equivalent _ _ _ _).mpr hl f h⟩

theorem pivotEntry : Claim.pivotEntry := by
  intro c ep x hx
  obtain ⟨s,hs,hh⟩ := Poly.cones 3 _ (witness hx) x hx.2.1
    (fun i => ⟨(hx.2.2.2.1 i).1.le,(hx.2.2.2.1 i).2.le⟩) hx.2.2.2.2
  rw [pivotRoots,hs];exact hh

theorem nonnegative (h : Claim.pivotTrees) (hx : pivotDomain c ep x) (j : Fin 64) :
    0 ≤ (pivotForm c ep SP.coord j).value x := by
  obtain ⟨s,hs,hp,w,hw,he⟩ := pivotEntry _ _ _ hx
  rw [funext he]
  exact (Sparse.pivotLocal _ _ _ s w hw).2 hp (h c ep hx.1 s hs j)

