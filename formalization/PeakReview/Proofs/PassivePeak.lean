module

public import PeakReview.Proofs.Loss

/-! Passing from three-action blocks and positive perturbations to the exact all-time peak. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

variable {A : Plant 2} {w : Noise 2}

theorem span_of_good {F : Rows 2} (hf : good D F) : spanBound D F := by
  intro i j
  obtain ⟨hn,hc,_,hs⟩ := hf i
  obtain ⟨p,d,hp,hm,he⟩ := (rad_greatest hn hc (axis j)).1
  rw [he,dot_axis]
  have hb : |p j|+|d j| ≤ D := abs_pair.mp ⟨hs hp j,hs hm j⟩
  linarith [abs_nonneg (p j)]

theorem full_block (hD : 0 ≤ D) (ha : fits (prior 2 D) A) (hw : legal w) (t : ℕ) :
    let K := functional 2 D
    let F := fun i => info D K A w (t+i)
    let x := fun i => state K A w 0 (t+i)
    centerBlock F x A ∧ spanBound D (F 0) := by
  let K := functional 2 D
  have hg (j) := info_good hD K ha hw (t+j)
  have hk (j) : command K A w (t+j) = predict (info D K A w (t+j)) (state K A w 0 (t+j)) :=
    functional_eq (pop_of_good (hg j))
  refine ⟨⟨?_,?_⟩,span_of_good (hg 0)⟩
  · intro i _
    refine ⟨fits_path K _ ha hw _,fun j => ⟨(hg i j).2.1,(hg i j).2.2.1⟩,?_⟩
    dsimp only
    rw [←Nat.add_assoc,functional_step ha hw (t+i),add_sub_cancel_left]
    exact hw _
  intro i _ j
  dsimp only
  rw [←Nat.add_assoc,info_succ]
  rw [show command (functional 2 D) A w (t+i) = _ from hk i]

theorem close_upper {F : ℕ → Rows 2} {x : ℕ → Point} (hD : 0 ≤ D)
    (h : centerBlock F x A) (hs : spanBound D (F 0)) : ‖x 3‖ ≤ passivePeak D := by
  have ht : Tendsto passivePeak (𝓝[>] D) (𝓝 (passivePeak D)) :=
    (show Continuous passivePeak by unfold passivePeak;fun_prop).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact Passive.upper (hD.trans_lt hr) h (fun i j => (hs i j).trans (le_of_lt hr))

theorem functional_upper (hD : 0 ≤ D) :
    peak D (functional 2 D) ≤ ENNReal.ofReal (passivePeak D) := by
  apply peak_le
  intro A ha w hw t
  rcases le_or_gt t 3 with h|h
  · exact (initial_three hD ha hw t h).trans (by unfold P passivePeak;nlinarith)
  obtain ⟨hb,hs⟩ := full_block hD ha hw (t-3)
  have he := close_upper hD hb hs
  simpa only [Nat.sub_add_cancel h.le] using he

theorem functional_peak (hD : 0 ≤ D) :
    peak D (functional 2 D) = ENNReal.ofReal (passivePeak D) := by
  apply le_antisymm (functional_upper hD)
  rcases hD.eq_or_lt with hD|hD
  · subst D
    simpa [passivePeak,peak] using (one_gamma (by decide : 1 ≤ 2) (le_refl (0:ℝ))).trans
      (allValue_le_cost (functional 2 0))
  let f := fun ε : ℝ => passivePeak D-6*D^3*ε
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (f ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (passivePeak D))) := by
    have hc : Continuous (fun ε : ℝ => ENNReal.ofReal (f ε)) :=
      ENNReal.continuous_ofReal.comp (show Continuous f by unfold f;fun_prop)
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply le_of_tendsto ht
  have hm : 0 < min 1 (min (1/(2*D)) (1/(2*D^2))) := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hm)] with ε he he'
  obtain ⟨A,w,hA,hw,_,_,_,hh⟩ := Loss.lower hD (ε := ε) ⟨he,he'⟩
  exact (ENNReal.ofReal_le_ofReal hh).trans (state_le_allCost hA hw 4)

