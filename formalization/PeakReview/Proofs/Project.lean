module

public import PeakReview.Proofs.Euclidean

/-! Minimum-energy matrix estimate and the exact squared-increment budget. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Energy

variable {D : ℝ} {F : Rows n} {A B : Plant n}

theorem mix_sq (a b : Vec n) (t : ℝ) :
    eu ((1-t) • a + t • b)^2 =
      (1-t)*eu a^2 + t*eu b^2 - t*(1-t)*eu (b-a)^2 := by
  simp only [eu_sq,Finset.mul_sum,← Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem row_proj {U : Set (Vec n)} (hc : Convex ℝ U) {a b : Vec n}
    (ha : a ∈ U) (hu : IsMinOn (fun x => eu x^2) U a) (hb : b ∈ U) :
    eu (b-a)^2 ≤ eu b^2 - eu a^2 := by
  have ht : Tendsto (fun t : ℝ => (1-t)*eu (b-a)^2) (𝓝[>] 0) (𝓝 (eu (b-a)^2)) := by
    have h : Continuous (fun t : ℝ => (1-t)*eu (b-a)^2) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht h1
  have hp : 0 < t := ht
  have h1' : t < 1 := h1
  have hm : eu a^2 ≤ eu ((1-t) • a + t • b)^2 :=
    hu (hc ha hb (by linarith) hp.le (by ring))
  rw [mix_sq] at hm
  apply le_of_mul_le_mul_left _ hp
  linarith

def Optimal (F : Rows n) (A : Plant n) :=
  fits F A ∧ ∀ i, ∀ b ∈ F i, eu (b-A i)^2 ≤ eu b^2 - eu (A i)^2

theorem optimal_exists (hf : good D F) : ∃ A, Optimal F A := by
  have hc : Continuous (fun x : Vec n => eu x^2) := by
    simp only [eu_sq]
    fun_prop
  choose a ha hm using fun i => (hf i).2.1.exists_isMinOn (hf i).1 hc.continuousOn
  exact ⟨Matrix.of a,ha,fun i _ hb => row_proj (hf i).2.2.1 (ha i) (hm i) hb⟩

theorem Optimal.diff (h : Optimal F A) (hb : fits F B) :
    sqFrob (B-A) ≤ sqFrob B - sqFrob A := by
  rw [frob_rows,frob_rows,frob_rows,←Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => h.2 i _ (hb i)

theorem Optimal.proj (h : Optimal F A) : projects F A :=
  ⟨h.1,fun _ hb => sub_nonneg.mp ((frob_nonneg _).trans (h.diff hb))⟩

theorem Optimal.unique (h : Optimal F A) (hb : projects F B) : B = A := by
  have hz : sqFrob (B-A) = 0 :=
    le_antisymm ((h.diff hb.1).trans (sub_nonpos.mpr (hb.2 A h.1))) (frob_nonneg _)
  rw [frob_rows] at hz
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz
  exact sub_eq_zero.mp (Matrix.ext fun i => congrFun (eu_eq_zero.mp (sq_eq_zero_iff.mp
    (he i (Finset.mem_univ _)))))

theorem project (hf : good D F) : Optimal F (leastMatrix F) ∧ ∃! A, projects F A := by
  obtain ⟨A,ha⟩ := optimal_exists hf
  have hp : ∃ A, projects F A := ⟨A,ha.proj⟩
  rw [leastMatrix,dite_eq_left hp,ha.unique (Classical.choose_spec hp)]
  exact ⟨ha,A,ha.proj,fun _ hb => ha.unique hb⟩

theorem increment (F : ℕ → Rows n) (hf : ∀ t, good D (F t))
    (hs : ∀ t i, F (t+1) i ⊆ F t i) (ha : ∀ t, fits (F t) A) (T : ℕ) :
    let M := fun t => leastMatrix (F t)
    ∑ t ∈ Finset.range T, sqFrob (M (t+1) - M t) ≤ sqFrob A := by
  intro M
  calc
    _ ≤ ∑ t ∈ Finset.range T, (sqFrob (M (t+1)) - sqFrob (M t)) :=
      Finset.sum_le_sum fun t _ => (project (hf t)).1.diff
        (fun i => hs t i ((project (hf (t+1))).1.1 i))
    _ = _ := Finset.sum_range_sub (fun t => sqFrob (M t)) T
    _ ≤ sqFrob A := (sub_le_self _ (frob_nonneg _)).trans ((project (hf T)).1.proj.2 _ (ha T))

