module

public import PeakReview.Proofs.SelectionRadius
public import PeakReview.Proofs.MixUse
public import PeakReview.Proofs.TermBound
public import PeakReview.Proofs.TermRun
public import PeakReview.Proofs.LateBlock
public import PeakReview.Proofs.MixedLocal
public import PeakReview.Proofs.TerminalLocal

/-! Transfer the mixed and terminal inequalities back to arbitrary times of the actual centering block. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Blocks

open Store

variable {r : Run} {v z f p g : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool} {i j : Fin 2} {D : ℝ}

theorem two_steps (hm : Claim.mixed) (hr : r.valid) (hl : r.large = false)
    (hu : r.untilState t (t+2)) : ‖r.x (t+2)‖ ≤ P r.D := by
  apply next_pair hr (hu.2 (t+1) (by omega) (by omega))
  intro i f hf g hg
  obtain ⟨ε,p,l,a,b,F,_,hs,he⟩ := Rebase.toMixed r hr hl t hu i f hf g hg
  obtain ⟨d,hd⟩ := Cuts.mixSelection _ _ _ _ _ _ _ _ _ hs
  rw [he]
  exact Cuts.mixUse _ _ _ _ _ _ _ _ _ hs (hm d _ hd)

theorem triple_step (ht : Claim.terminal) (hr : r.valid) (hk : t ≤ k)
    (hu : r.untilState t (k+3))
    (hx : if r.large then k = t ∧ (r.atTime (t-1)).phase = .waiting ∧ ‖r.Z t‖ < 2
      else ‖r.Z k‖ ≤ 3/(2-1/r.D)) :
    ‖r.x (k+3)‖ ≤ P r.D := by
  apply next_pair hr (hu.2 (k+2) (by omega) (by omega))
  intro i f hf g hg
  obtain ⟨ε,d,H,_,hd,_,hq,_,_,_,hy,he⟩ := Rebase.toTerminal r hr t k hk hu hx i f hf g hg
  have hs := Terminal.terminalUse d H _ hd hy (ht d H hd)
  rw [hq,one_div_one_div] at hs
  exact he.le.trans hs

theorem switch_of_inputs (hm : Claim.mixed) (ht : Claim.terminal) : Claim.switchBounds := by
  intro r hr t
  constructor
  · intro hl l h₁ hu
    rcases h₁.eq_or_lt with rfl|hh
    · exact two_steps hm hr hl hu
    obtain ⟨k,rfl⟩ : ∃ k, l = k+3 := ⟨l-3,by omega⟩
    have hk : t ≤ k := by omega
    rcases le_total ‖r.Z k‖ (3/(2-1/r.D)) with hs|hs
    · exact triple_step ht hr hk hu (by rw [hl,ite_eq_right Bool.false_ne_true];exact hs)
    exact (lateBlock r hr t k hk hu hs).1.trans (lateBlock r hr t k hk hu hs).2
  intro hl hu hw hz
  exact triple_step ht hr le_rfl hu (by simp [hl,hw,hz])

theorem switch_of_trees (hm : Claim.mixTrees) (ht : Claim.termTrees) : Claim.switchBounds :=
  switch_of_inputs (Mesh.mixed_of_trees hm) (Mesh.terminal_of_trees ht)

