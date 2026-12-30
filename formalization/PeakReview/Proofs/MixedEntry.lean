module

public import PeakReview.Proofs.OrientRoots

/-! All regions and both relative signs on each vector of the mixed cover. -/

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

variable {p : Mix} {D : ℕ} {i : Fin 12} {c₀ : Cell 6}

def mixK (d : ℕ) := if d=2 then mScale else 6*mScale

theorem mix_box (h : mixDomain D p) :
    D < 3 ∧ (mScale:ℝ)*‖p.z‖ ≤ mixK D ∧ ‖p.v‖ ≤ 1+oneNorm p.z := by
  obtain ⟨ha,hb,_,_,_,_,_,hv,hw,_,_,_,_,_,hr⟩ := h
  have hx : ‖p.v‖ ≤ 1+oneNorm p.z := by
    rw [norm_max]
    refine max_le ?_ hw
    unfold oneNorm
    linarith only [hv,mul_nonneg ha.1 (abs_nonneg (p.z 0)),mul_nonneg hb.1 (abs_nonneg (p.z 1)),
      abs_nonneg (planePair p.a p.b ⬝ᵥ p.z)]
  rcases hr with ⟨rfl,hh,_⟩|⟨rfl,hh,_⟩|⟨rfl,hh,_⟩
  · exact ⟨by decide,by simp [mixK,mScale];linarith [hh.2.1],hx⟩
  · exact ⟨by decide,by simp [mixK,mScale];linarith [hh.2.1],hx⟩
  exact ⟨by decide,by simp [mixK,mScale];linarith,hx⟩

theorem mixEntry : Claim.mixEntry := by
  intro d p hp
  obtain ⟨hd,hz,hv⟩ := mix_box hp
  obtain ⟨p₁,hp₁⟩ := on_ray p.z
  obtain ⟨p₂,hp₂⟩ := on_ray p.v
  obtain ⟨i,he,h₁,h₂⟩ := mix_signs ⟨d,hd⟩ p₁ p₂
  change i.val/4 = d at he
  subst p₁ p₂
  have hz' := ray_unit mpos hp₁ hz
  have hv' := ray_unit mpos hp₂ (entry_next mpos hz hv)
  refine ⟨i,he,⟨hp₁,hp₂⟩,?_⟩
  have hc := in6 (p := p) hz' hv' (inside mpos hp.1) (inside mpos hp.2.1)
  simpa only [mixRoot,he,mixK,unitI,cell6] using hc

