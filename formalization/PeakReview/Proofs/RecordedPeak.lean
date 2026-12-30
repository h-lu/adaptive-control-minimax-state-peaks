module

public import PeakReview.Proofs.Recorded

/-! The three-strip recorder attains the same exact all-time peak as functional centering. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Store

variable {A : Plant 2} {w : Noise 2} {m : Memory} {f : Files} {B : Rows 2}
  {k l t : ℕ} {step : Step} {v : Point}

theorem fourth (hD : 0 ≤ D) (ha : fits (prior 2 D) A) (hw : legal w) :
    pos D recordStep A w 4 = state (functional 2 D) A w 0 4 := by
  obtain ⟨hp,_,hk⟩ := recorded_prefix hD ha hw (by decide : 3 ≤ 3)
  have he := congrArg lastState hp
  change state _ _ _ _ 3 = state _ _ _ _ 3 at he
  rw [pos,state_succ,state_succ (functional 2 D) A w 0 3,he]
  exact congrArg (fun u => A *ᵥ state (functional 2 D) A w 0 3 + u + w 3) hk

theorem record_peak (hD : 0 ≤ D) :
    peak D (online D recordStep) = ENNReal.ofReal (passivePeak D) := by
  apply le_antisymm
  · apply peak_le
    intro A ha w hw t
    rcases le_or_gt t 3 with h|h
    · obtain ⟨hp,_,_⟩ := recorded_prefix hD ha hw h
      rw [show state (online D recordStep) A w 0 t = state (functional 2 D) A w 0 t from
        congrArg lastState hp]
      exact (initial_three hD ha hw t h).trans (by unfold P passivePeak;nlinarith)
    obtain ⟨hb,hs⟩ := record_block hD ha hw (t-3)
    have he := close_upper hD hb hs
    simpa only [Nat.sub_add_cancel h.le,pos] using he
  rcases hD.eq_or_lt with hD|hD
  · subst D
    simpa [passivePeak,peak] using (one_gamma (by decide : 1 ≤ 2) (le_refl (0:ℝ))).trans
      (allValue_le_cost (online 0 recordStep))
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (passivePeak D-6*D^3*ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (passivePeak D))) := by
    have hc : Continuous (fun ε : ℝ => ENNReal.ofReal (passivePeak D-6*D^3*ε)) :=
      ENNReal.continuous_ofReal.comp (show Continuous (fun ε => passivePeak D-6*D^3*ε) by fun_prop)
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply le_of_tendsto ht
  have hm : 0 < min 1 (min (1/(2*D)) (1/(2*D^2))) := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hm)] with ε he he'
  obtain ⟨A,w,hA,hw,_,_,_,hh⟩ := Loss.lower hD (ε := ε) ⟨he,he'⟩
  rw [←fourth hD.le hA hw] at hh
  exact (ENNReal.ofReal_le_ofReal hh).trans (state_le_allCost hA hw 4)

