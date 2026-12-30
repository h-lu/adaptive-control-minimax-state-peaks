module

public import PeakReview.Proofs.Controllers
public import PeakReview.Proofs.Tenth

/-! The large controller uses just the fourth domain of the terminal calculation. The first two steps use the selected section. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

def largeCheck : Prop :=
  ∀ i : Fin 32, i.val / 8 = 3 → verifyTree (termNode i) 144 (termRoot i) = true

theorem largeTerminal (hc : largeCheck) (p : Later) (hp : termDomain 3 p) : termGoal p := by
  obtain ⟨i,hi,hs,hv⟩ := termEntry 3 p hp
  by_contra hn
  exact Check.treeSound _ _ _ (termLocal i p).2 144 _ (hc i hi) ⟨covered_self hv,hv,hs,hi.symm ▸ hp,hn⟩

end Mesh

namespace Plane.Blocks.Large

open Store

variable {r : Run} {k t : ℕ}

theorem triple (hc : Mesh.largeCheck) (hr : r.valid) (hl : r.large = true)
    (hu : r.untilState t (t+3)) (hw : (r.atTime (t-1)).phase = .waiting) (hz : ‖r.Z t‖ < 2) :
    ‖r.x (t+3)‖ ≤ P r.D := by
  apply next_pair hr (hu.2 (t+2) (by omega) (by omega))
  intro i f hf g hg
  obtain ⟨ε,d,H,_,hd,hlarge,hq,_,_,_,hy,he⟩ :=
    Rebase.toTerminal r hr t t le_rfl hu (by simp [hl,hw,hz]) i f hf g hg
  obtain rfl : d = 3 := hlarge.mpr hl
  have hs := Terminal.terminalUse 3 H _ hd hy (Mesh.largeTerminal hc H hd)
  rw [hq,one_div_one_div] at hs
  exact he.le.trans hs

theorem large_late (hc₀ : Mesh.largeCheck) (hr : r.valid) (hl : r.large = true)
    (hk : t ≤ k) (hu : r.untilState t (k+3)) : ‖r.x (k+3)‖ ≤ P r.D := by
  have hD := Rebase.large hr hl
  rcases lt_or_ge ‖r.Z k‖ 2 with hz|hz
  · obtain rfl : t = k := hk.eq_of_not_lt (fun h => hz.not_ge (hD.trans (Rebase.after_Z hr hu h)))
    have hw : (r.atTime (t-1)).phase = .waiting := by
      apply was_waiting hu.1.2.1
      intro hd
      rw [Rebase.z_bound r _ hr] at hz
      exact hz.not_ge (hD.trans (le_mul_of_one_le_right (pos hr).le (delayed_size hd).le))
    exact triple hc₀ hr hl hu hw hz
  have hq : 1/r.D ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hD
  have hz' : 3/(2-1/r.D) ≤ ‖r.Z k‖ :=
    le_trans ((div_le_iff₀ (by linarith : 0 < 2-1/r.D)).mpr (by linarith)) hz
  obtain ⟨h₁,h₂⟩ := lateBlock r hr t k hk hu hz'
  exact h₁.trans h₂

theorem center_size (hc₀ : Mesh.largeCheck) (hs' : Claim.largeSelection)
    (hr : r.valid) (hl : r.large = true) (hc : (r.atTime k).phase = .centering) : ‖r.x (k+1)‖ ≤ P r.D := by
  obtain ⟨t,ht,hu⟩ := last_switch hc
  rcases ht.eq_or_lt with rfl|ht
  · exact switch_first hr hu.1
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt ht) with rfl|hn
  · exact (hs' r hr hl t hu.1).2.2.2.2.2 hu
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  exact large_late hc₀ hr hl (by omega : t ≤ j) hu

theorem run_bound (hc₀ : Mesh.largeCheck) (hs' : Claim.largeSelection)
    (hr : r.valid) (hl : r.large = true) (k : ℕ) : ‖r.x k‖ ≤ P r.D := by
  cases k with
  | zero => rw [Run.x,state_zero,norm_zero];exact (P_pos (pos hr).le).le
  | succ k =>
    by_cases hc : (r.atTime k).phase = .centering
    · exact center_size hc₀ hs' hr hl hc
    by_cases hd : (r.atTime k).phase = .delayed
    · exact before_size hr (.inr ⟨hl,hd⟩)
    have hw := was_waiting hc hd
    apply from_small hr (wait_eq hw).1
    linarith only [large_wait hl hw,Gain.sum_le (r.x k),pos hr]


theorem largePeak (hc : Mesh.largeCheck) (hs : Claim.largeSelection)
    (D : ℝ) (hd : 2 ≤ D) : peak D (completePolicy true D) = ENNReal.ofReal (P D) := by
  apply (Fire.optimal (D := D) (by linarith) ?_).2
  apply peak_le
  intro A ha w hw t
  exact run_bound hc hs (r := ⟨true,false,D,A,w⟩) ⟨hd,ha,hw⟩ rfl t

theorem nonextension (hc : Mesh.largeCheck) (hs : Claim.largeSelection) : Claim.nonextension :=
  Nine.nonextension (largePeak hc hs)

