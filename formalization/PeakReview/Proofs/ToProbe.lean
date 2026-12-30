module

public import PeakReview.Proofs.ProbeModel

/-! Transfer of both real pre-switch implementations to the signed scalar probe. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Blocks

open Store

variable {r : Run} {v f : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool}

variable {lam : ℝ} {ε g : Point} {B : Probe} {H : Plant 2}

theorem scalar_pair (hr : r.valid) (hb : before r t) (hf : both r t i f) (hg : both r t i g) :
    ∃ (ε : Point) (B : Probe) (w : Point) (lam : ℝ),
      signs ε ∧ B.i = i ∧ (B.z = signed ε (r.Z t) ∨ B.z = 0) ∧
      B.x = signed ε (r.x t) ∧ B.data ∧ |B.s| ≤ 1/r.D ∧ B.survives r.D w ∧
      signed ε (r.x (t+1)) = B.second r.D lam w ∧
      (r.large = false → waitTest r.D B.z B.x ∧ lam = 0) ∧
      (r.large = true → B.exitData r.D ∧ lam = StatePeaks.gain B.z B.x) ∧
      |(f-g) ⬝ᵥ r.x (t+1)|/2 = |r.D * (B.d ⬝ᵥ B.second r.D lam w)| := by
  obtain ⟨z,lam,h⟩ := raw_exists hr hb
  obtain ⟨B,w,rfl,rfl,hx,hu,hs,hy,hd⟩ := h.model hr hf hg
  obtain ⟨ε,he,hb'⟩ := reorient_data hu
  have hp : |(reorient ε B).s| ≤ 1/r.D := by
    rw [s_sign he,le_div_iff₀ (pos hr),mul_comm]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hs.2
  have h' := (x_sign he B).trans (congrArg (signed ε) hx)
  refine ⟨ε,reorient ε B,signed ε w,lam,he,rfl,?_,h',hb',hp,?_,?_,?_,?_,?_⟩
  · rcases h.coord with hh|hh
    · exact .inl (congrArg (signed ε) hh)
    exact .inr (by simp [reorient,hh,signed,funext_iff])
  · rw [Probe.survives,s_sign he,signed_norm he,abs_sign he]
    exact hs
  · rw [second_sign he,hy]
  · intro hm
    rw [h']
    exact ⟨(wait_sign he).mpr (h.wait hm).1,(h.wait hm).2⟩
  · intro hl
    obtain ⟨hD,hz,hv,hn,hg⟩ := h.delay hl
    refine ⟨⟨hb',hD,?_,?_,?_,hp⟩,?_⟩
    · rw [reorient,signed_norm he];exact hz
    · rw [h',signed_norm he];exact hv
    · rw [h'];exact fun hh => hn ((now_sign he).mp hh)
    rw [h'];exact hg.trans (gain_sign he _ _).symm
  rw [second_sign he,hy]
  exact hd.trans (by rw [reorient,dot_sign he])

theorem toProbe : Claim.toProbe := by
  intro r hr t m hb y E i f hf g hg
  exact scalar_pair hr hb (both_update hb hf) (both_update hb hg)

