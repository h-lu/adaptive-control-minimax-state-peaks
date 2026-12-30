module

public import PeakReview.Proofs.RowLimit

/-! Observation sets, compactness of responses and the upper limit of a closed cut. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

open Metric

variable {D : ℝ} {F G : Rows n} {Fs : ℕ → Rows n}
  {x y : Vec n} {xs ys : ℕ → Vec n}

theorem dot_bound (a b : Vec n) : |a ⬝ᵥ b| ≤ n * ‖a‖ * ‖b‖ := by
  rw [dotProduct, mul_assoc]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (abs_coord _ _) (abs_coord _ _) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp

theorem obs_ne (hp : populated F) (x : Vec n) : (observations F x).Nonempty := by
  obtain ⟨A,hA⟩ := exists_fits hp
  exact ⟨_,obs_iff.mpr ⟨A,0,hA,by simp,rfl⟩⟩

theorem obs_compact (hf : good D F) (x : Vec n) : IsCompact (observations F x) := by
  let f : Plant n × Vec n → Vec n := fun t => t.1 *ᵥ x + t.2
  have hc : Continuous f := (continuous_fst.matrix_mulVec continuous_const).add continuous_snd
  have he : observations F x = f '' ({A : Plant n | fits F A} ×ˢ closedBall (0 : Vec n) 1) := by
    ext y
    rw [obs_iff]
    constructor
    · rintro ⟨A,w,hA,hw,rfl⟩
      exact ⟨(A,w),⟨hA,mem_closedBall.mpr (by simpa using hw)⟩,rfl⟩
    · rintro ⟨⟨A,w⟩,⟨hA,hw⟩,rfl⟩
      exact ⟨A,w,hA,by simpa using mem_closedBall.mp hw,rfl⟩
  rw [he]
  exact ((compact_fits (F := F) fun i => (hf i).2.1).prod (isCompact_closedBall _ _)).image hc

theorem obs_bound (hD : 0 ≤ D) (hf : good D F) (hy : y ∈ observations F x) :
    ‖y‖ ≤ n*D*‖x‖ + 1 := by
  rw [norm_iff (by positivity)]
  intro i
  obtain ⟨a,ha,h⟩ := hy i
  have hn := (norm_iff hD).mpr ((hf i).2.2.2 ha)
  have hb := (dot_bound a x).trans (by gcongr : n*‖a‖*‖x‖ ≤ n*D*‖x‖)
  rw [abs_le] at h hb ⊢
  constructor <;> linarith

theorem obs_uniform (hD : 0 ≤ D) (hs : ∀ j, good D (Fs j))
    (hx : Tendsto xs atTop (𝓝 x)) :
    ∃ C : ℝ, ∀ j, ∀ y ∈ observations (Fs j) (xs j), ‖y‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isBounded_range_of_tendsto _ hx).exists_norm_le
  refine ⟨n*D*C+1, fun j y hy => (obs_bound hD (hs j) hy).trans ?_⟩
  have he := hC (xs j) (Set.mem_range_self j)
  gcongr

theorem norm_subseq {C : ℝ} (h : ∀ j, ‖ys j‖ ≤ C) :
    ∃ (y : Vec n) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (ys ∘ φ) atTop (𝓝 y) := by
  obtain ⟨y,_,φ,hφ,ht⟩ := (isCompact_closedBall (0 : Vec n) C).tendsto_subseq
    (x := ys) (fun j => mem_closedBall.mpr (by simpa using h j))
  exact ⟨y,φ,hφ,ht⟩

theorem upper_cut (hD : 0 ≤ D) (hf : good D F) (hs : ∀ j, good D (Fs j))
    (hr : rowLimit Fs F) (hx : Tendsto xs atTop (𝓝 x))
    (hm : ∀ j, ys j ∈ observations (Fs j) (xs j)) :
    ∃ (φ : ℕ → ℕ) (y : Vec n) (G : Rows n), StrictMono φ ∧
      Tendsto (ys ∘ φ) atTop (𝓝 y) ∧ y ∈ observations F x ∧
      rowLimit (fun j => update (Fs (φ j)) (xs (φ j)) (ys (φ j))) G ∧
      good D G ∧ (∀ i, G i ⊆ update F x y i) := by
  obtain ⟨C,hC⟩ := obs_uniform hD hs hx
  obtain ⟨y,φ,hφ,hy⟩ := norm_subseq (ys := ys) fun j => hC j _ (hm j)
  obtain ⟨ψ,G,hψ,hg,hG⟩ := rows_subseq hD (Fs := fun j => update
    (Fs (φ j)) (xs (φ j)) (ys (φ j))) (fun j => update_good (hs _) (hm _))
  have ht := (hφ.comp hψ).tendsto_atTop
  have hi := update_limit_subset hf (fun j => hs (φ (ψ j))) (rows_comp hr ht)
    (hx.comp ht) (hy.comp hψ.tendsto_atTop) (fun _ => hm _) hG hg
  exact ⟨φ ∘ ψ,y,G,hφ.comp hψ,hy.comp hψ.tendsto_atTop,
    fun i => (hG i).1.mono (hi i),hg,hG,hi⟩

