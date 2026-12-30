module

public import PeakReview.Proofs.TapeBounds

/-! Using the actual transverse support about the coefficient box center. -/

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

theorem Data.prefix (h : Data p) : Prefix p.toTape p.t := h

def deviations (p : Trial) := (fun d => |(d-center (p.F p.t p.j)) ⬝ᵥ p.z|/p.D) '' p.F p.t p.j

theorem Data.greatest (h : Data p) : IsGreatest (deviations p) p.r := by
  have hs := closed_row h.band.old p.j
  have hc : IsCompact (deviations p) := hs.compact.image
    (show Continuous (fun d => |(d-center (p.F p.t p.j)) ⬝ᵥ p.z|/p.D) by
      exact ((continuous_id.sub continuous_const).dotProduct continuous_const).abs.div_const _)
  exact ⟨hc.sSup_mem (hs.pop.image _),fun _ hx => le_csSup hc.bddAbove hx⟩

theorem Data.transverse (h : Data p) : p.V ≤ 1/p.D+p.r := by
  have hd := h.prefix.fits le_rfl p.j
  have he : |p.after p.j - (p.A p.j-center (p.F p.t p.j)) ⬝ᵥ p.z| ≤ 1 := h.band.data p.j _ hd
  have hr : |(p.A p.j-center (p.F p.t p.j)) ⬝ᵥ p.z| / p.D ≤ p.r :=
    h.greatest.2 ⟨_,h.prefix.fits (Nat.le_succ p.t) p.j,rfl⟩
  have h₀ := (abs_sub_abs_le_abs_sub _ _).trans he
  rw [Trial.V,div_le_iff₀ h.pos]
  linarith [(div_le_iff₀ h.pos).mp hr,div_mul_cancel₀ (1:ℝ) h.pos.ne']

theorem Data.support (h : Data p) : 0 ≤ p.r ∧ p.r ≤ p.G*p.v+p.H*p.s := by
  obtain ⟨d,hd,he⟩ := h.greatest.1
  change |(d-center (p.F p.t p.j)) ⬝ᵥ p.z|/p.D = p.r at he
  rw [←he]
  refine ⟨div_nonneg (abs_nonneg _) h.pos.le,(div_le_iff₀ h.pos).mpr ?_⟩
  have ht := (closed_row h.band.old p.j).sweep_le hd p.z p.j
  rw [fraction h.pos,show other p.j = p.i from twice p.i,mul_comm p.D] at ht
  exact ht

theorem Data.safe (h : Data p) : p.f*p.s+p.e*p.v ≤ 2+2*p.D :=
  h.prefix.safe _ le_rfl _

theorem Data.other_safe (h : Data p) : p.G*p.v+p.H*p.s ≤ 2+2*p.D := by
  have ht := h.prefix.safe _ le_rfl p.j
  rw [show other p.j = p.i from twice p.i] at ht
  exact ht

theorem Data.prev (h : Data p) : p.s ≤ 1+p.L-2*max (p.f*p.m) (p.e*p.nMag) := by
  have ht := h.prefix.previous p.i
  rw [Trial.L,←add_assoc]
  exact ht

theorem Data.prev' (h : Data p) :
    p.v ≤ 1+p.radAt (p.t-1) p.j p.j*p.nMag+p.radAt (p.t-1) p.j p.i*p.m -
      2*max (p.G*p.nMag) (p.H*p.m) := by
  have ht := h.prefix.previous p.j
  dsimp only at ht
  rw [show other p.j = p.i from twice p.i] at ht
  exact ht

