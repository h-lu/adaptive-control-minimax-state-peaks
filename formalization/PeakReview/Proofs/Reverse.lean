module

public import PeakReview.Proofs.MeshCells

/-! The three reverse projection cuts retain the same strict counterexample. -/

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

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

theorem reverse : Claim.reverse := by
  intro d h hd hv z v x A B q s f g q₂ h₁ m N hz hv' hx ha hb _ _ hq hl hs hu hr hm hf hg
  obtain ⟨hA,sA,hB,sB,htop,hcap⟩ := back_bounds (N := N) rfl (data hd) hv ha hb hl hq.1 hf hg hs hu
  obtain ⟨x',a₁,b₁,ex,hx',ha₁,hb₁,sx,sa₁,sb₁⟩ := contract tpos hx hA hB hcap
  obtain ⟨v',a₂,b₂,ev,hv'',ha₂,hb₂,sv,sa₂,sb₂⟩ := contract tpos hv' ha₁ hb₁ hr
  obtain ⟨z',a₃,b₃,ez,hz',ha₃,hb₃,sz,sa₃,sb₃⟩ := contract tpos hz ha₂ hb₂ hm
  have hi := in9 (H := h) hz' hv'' hx' ha₃ hb₃ hq
  refine ⟨_,?_,hi,induced hi (sub9 sz sv sx (((sA.trans sa₁).trans sa₂).trans sa₃)
    (((sB.trans sb₁).trans sb₂).trans sb₃) (sub.refl _))⟩
  dsimp only [N] at htop ex
  simp only [reverseCuts,guard,htop,↓reduceIte,ex,ev,ez,Option.bind_eq_bind,
    Option.pure_def,Option.bind,cell9]

