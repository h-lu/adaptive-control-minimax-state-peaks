module

public import PeakReview.Proofs.Older

/-! Support bounds are applied to the actual maximizing pairs and the fixed pair center. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p : Point} {i j : Fin 2} {K : Policy 2}

namespace Terminal

open Cuts

variable {h : Later} {d : ℕ} {I : Family} {q g e m w σ : ℝ} {L f v δ : Point} {S : Set Point} {F : Rows 2}

theorem Data.beta_radius (H : Data d h) (I : Family) (hi : I ≠ .star) :
    radiusV h I.row ≤ beta d h I h.v := by
  obtain ⟨p,δ,hp,hm,he⟩ := (rad_greatest (H.active I.row).1 (H.active I.row).2.1 h.v).1
  have hδ : δ ∈ difference h I :=
    ⟨_,hp,_,hm,fun h => (hi h).elim,.inl (by rw [←one_div];module)⟩
  rw [radiusV,he];exact H.bound hδ _

theorem Data.beta_x (H : Data d h) (I : Family) (hp : p ∈ h.next I.row)
    (hu : u ∈ h.next I.row) (hi : I=.star → p=h.p) :
    |(p-u) ⬝ᵥ h.x|/2 ≤ beta d h I h.x := by
  rw [←signed_value abs_one]
  exact H.bound (signed_member abs_one (H.active_sub _ hp) (H.active_sub _ hu) hi) _

theorem actual : Claim.actual := by
  intro d h ht
  have H := data ht
  refine ⟨fun I => ⟨H.relaxed I,fun L _ _ hf => H.bound hf L⟩,H.beta_radius .first (by decide),
    H.beta_radius .second (by decide),?_,H.beta_x .star H.center H.lower.1 (fun _ => rfl),
    H.beta_x .second H.member H.upper.1 (by simp)⟩
  obtain ⟨f,_,_,hω,_,hl,_⟩ := (terminalPair d h ht).1
  have hh := hl.trans ((le_abs_self _).trans (H.bound hω _))
  change |h.x 0|-h.q+3*h.r/2 ≤ beta d h .star h.v at hh
  linarith only [hh]

