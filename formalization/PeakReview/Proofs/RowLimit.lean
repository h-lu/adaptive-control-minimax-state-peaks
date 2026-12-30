module

public import PeakReview.Proofs.Cube

/-! Sequential compactness, recovery of row elements and closedness of feasible transitions. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

open TopologicalSpace Metric

variable {D : ℝ} {F G : Rows n} {Fs Gs : ℕ → Rows n}
  {x y : Vec n} {xs ys : ℕ → Vec n}

theorem rows_const (F : Rows n) : rowLimit (fun _ => F) F := by
  intro i
  simp [hausdorffDist_self_zero]

theorem rows_comp (h : rowLimit Fs F) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    rowLimit (Fs ∘ φ) F := fun i => (h i).comp hφ

theorem dot_limit (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y)) :
    Tendsto (fun j => xs j ⬝ᵥ ys j) atTop (𝓝 (x ⬝ᵥ y)) :=
  ((continuous_fst.dotProduct continuous_snd).tendsto (x,y)).comp (hx.prodMk_nhds hy)

theorem row_nearest {S T : Set (Vec n)} (hs : IsCompact S) (ht : IsCompact T)
    (hn : T.Nonempty) {a : Vec n} (ha : a ∈ S) :
    ∃ b ∈ T, dist b a ≤ hausdorffDist T S := by
  obtain ⟨b,hb,he⟩ := ht.exists_infDist_eq_dist hn a
  refine ⟨b,hb,?_⟩
  rw [dist_comm, ← he, hausdorffDist_comm]
  exact infDist_le_hausdorffDist_of_mem ha
    (hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨a,ha⟩ hn hs.isBounded ht.isBounded)

theorem limit_mem {Ss : ℕ → Set (Vec n)} {S : Set (Vec n)}
    (hc : IsCompact S) (hn : S.Nonempty) (hs : ∀ j, IsCompact (Ss j))
    (hr : Tendsto (fun j => hausdorffDist (Ss j) S) atTop (𝓝 0))
    (hx : Tendsto xs atTop (𝓝 x)) (hm : ∀ j, xs j ∈ Ss j) : x ∈ S := by
  have hl : Tendsto (fun j => infDist (xs j) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => infDist_nonneg) (fun j => infDist_le_hausdorffDist_of_mem (hm j)
        (hausdorffEDist_ne_top_of_nonempty_of_bounded
          ⟨xs j,hm j⟩ hn (hs j).isBounded hc.isBounded))
  exact (hc.isClosed.mem_iff_infDist_zero hn).mpr
    (tendsto_nhds_unique (((continuous_infDist_pt S).tendsto x).comp hx) hl)

theorem approx_mem {Ss : ℕ → Set (Vec n)} {S : Set (Vec n)}
    (hc : IsCompact S) (hs : ∀ j, IsCompact (Ss j)) (hn : ∀ j, (Ss j).Nonempty)
    (hr : Tendsto (fun j => hausdorffDist (Ss j) S) atTop (𝓝 0)) (hx : x ∈ S) :
    ∃ xs : ℕ → Vec n, (∀ j, xs j ∈ Ss j) ∧ Tendsto xs atTop (𝓝 x) := by
  choose xs hm hd using fun j => row_nearest hc (hs j) (hn j) hx
  exact ⟨xs,hm,tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => dist_nonneg) hd)⟩

theorem row_mem (hf : good D F) (hs : ∀ j, good D (Fs j)) (hr : rowLimit Fs F)
    (i : Fin n) (hx : Tendsto xs atTop (𝓝 x)) (hm : ∀ j, xs j ∈ Fs j i) : x ∈ F i :=
  limit_mem (hf i).2.1 (hf i).1 (fun j => (hs j i).2.1) (hr i) hx hm

theorem row_approx (hf : good D F) (hs : ∀ j, good D (Fs j)) (hr : rowLimit Fs F)
    (i : Fin n) (hx : x ∈ F i) :
    ∃ xs : ℕ → Vec n, (∀ j, xs j ∈ Fs j i) ∧ Tendsto xs atTop (𝓝 x) :=
  approx_mem (hf i).2.1 (fun j => (hs j i).2.1) (fun j => (hs j i).1) (hr i) hx

theorem rows_subseq (hD : 0 ≤ D) (hs : ∀ j, good D (Fs j)) :
    ∃ (φ : ℕ → ℕ) (G : Rows n), StrictMono φ ∧ rowLimit (Fs ∘ φ) G ∧ good D G := by
  let B := {s : NonemptyCompacts (Vec n) | (s : Set (Vec n)) ⊆ box n D}
  have hc : IsCompact B := NonemptyCompacts.isCompact_subsets_of_isCompact
    (by rw [box_eq n hD]; exact isCompact_closedBall ..)
  let u : ℕ → Fin n → NonemptyCompacts (Vec n) :=
    fun j i => ⟨⟨Fs j i, (hs j i).2.1⟩, (hs j i).1⟩
  obtain ⟨g,hg,φ,hφ,ht⟩ := (isCompact_pi_infinite (fun _ : Fin n => hc)).tendsto_subseq
    (x := u) (fun j i => (hs j i).2.2.2)
  let G : Rows n := fun i => (g i : Set (Vec n))
  have hr : rowLimit (Fs ∘ φ) G := fun i =>
    tendsto_iff_dist_tendsto_zero.mp (tendsto_pi_nhds.mp ht i)
  refine ⟨φ,G,hφ,hr,?_⟩
  intro i
  refine ⟨(g i).nonempty,(g i).isCompact,?_,hg i⟩
  have ap := fun {a : Vec n} (ha : a ∈ G i) =>
    approx_mem (g i).isCompact (fun j => (hs (φ j) i).2.1) (fun j => (hs (φ j) i).1) (hr i) ha
  intro a ha b hb s t hs' ht' hsum
  obtain ⟨as',hA,ea⟩ := ap ha
  obtain ⟨bs',hB,eb⟩ := ap hb
  exact limit_mem (g i).isCompact (g i).nonempty (fun j => (hs (φ j) i).2.1) (hr i)
    ((ea.const_smul s).add (eb.const_smul t))
    (fun j => (hs (φ j) i).2.2.1 (hA j) (hB j) hs' ht' hsum)

theorem update_limit_subset (hf : good D F) (hs : ∀ j, good D (Fs j)) (hr : rowLimit Fs F)
    (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y))
    (hm : ∀ j, ys j ∈ observations (Fs j) (xs j))
    (hg : good D G) (hu : rowLimit (fun j => update (Fs j) (xs j) (ys j)) G) :
    ∀ i, G i ⊆ update F x y i := by
  intro i a ha
  obtain ⟨a',ha',ht⟩ := row_approx hg (fun j => update_good (hs j) (hm j)) hu i ha
  exact ⟨row_mem hf hs hr i ht (fun j => (ha' j).1),
    le_of_tendsto (((dot_limit ht hx).sub (tendsto_pi_nhds.mp hy i)).abs)
      (Eventually.of_forall fun j => (ha' j).2)⟩

