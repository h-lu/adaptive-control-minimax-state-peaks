module

public import PeakReview.Proofs.ReverseSubs

/-! A terminal contraction is contained in its input for every signed root, with no semantic violation hypothesis. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Depth

open Check

open E7

variable {P Q T P' Q' T' : Ray} {X Y Z X' Y' Z' : ZI} {N r g : ℤ} {D : ℕ} {c : Cell 9}

theorem subAdvance (hq : ordered Z) (he : advance D P Q T X Y Z = some c) :
    subcell (cell9 P Q T X Y Z) c := by
  dsimp only [advance] at he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  have hs : raySub Q (vCut D P Q X Y (projZ P X Y)) := ⟨sub.cap ..,sub.cap ..,rfl⟩
  exact extend (sub9 (raySub.refl _) hs (raySub.refl _) (sub.refl _) (sub.refl _)
    (sub.refl _)) (subStage (T := T) (s := ⟨⟨D,P,_,X,Y,_⟩,Z,_⟩) hq he)

theorem subProject (hq : ordered Z) (he : project D P Q T X Y Z = some c) :
    subcell (cell9 P Q T X Y Z) c := by
  dsimp only [project] at he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨⟨z,a₁,b₁⟩,hz,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨v,a₂,b₂⟩,hv,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨x,a₃,b₃⟩,hx,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨sz,sa₁,sb₁,_⟩ := subContract hz
  obtain ⟨sv,sa₂,sb₂,_⟩ := subContract hv
  obtain ⟨sx,sa₃,sb₃,_⟩ := subContract hx
  exact extend (sub9 sz sv ((subNorm ..).trans sx) ((sa₁.trans sa₂).trans sa₃)
    ((sb₁.trans sb₂).trans sb₃) (sub.refl _)) (subAdvance hq he)

theorem subRun (he : run D P Q T X Y Z = some c) :
    subcell (cell9 P Q T X Y Z) c := by
  dsimp only [run] at he
  obtain ⟨⟨z,v,q⟩,hs,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨sz,sv,sq,oq⟩ := subStart hs
  exact extend (sub9 sz sv (raySub.refl _) (sub.refl _) (sub.refl _) sq)
    (subProject oq he)

theorem subTerm {i : Fin 32} {b : Cell 9} (he : termContract i c = some b) :
    subcell c b := by
  rw [agree] at he
  have h := subRun he
  rw [repack] at h
  exact h

