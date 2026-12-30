module

public import PeakReview.Proofs.Files

/-! A finite convex hull of stored row sets and preservation of its linear predictions. -/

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

variable {S T : Set Point} {F : ℕ → Rows 2}

theorem compact_join (hs : IsCompact S) (ht : IsCompact T) : IsCompact (convexJoin ℝ S T) := by
  let C : Set (Point × Point × ℝ) := S ×ˢ (T ×ˢ Set.Icc 0 1)
  let f : Point × Point × ℝ → Point := fun r => (1-r.2.2) • r.1 + r.2.2 • r.2.1
  have he : convexJoin ℝ S T = f '' C := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨p,hp,q,hq,a,b,ha,hb,he,rfl⟩
      exact ⟨(p,q,b),⟨hp,hq,hb,by linarith⟩,by dsimp [f];rw [show 1-b=a by linarith]⟩
    rintro ⟨⟨p,q,b⟩,⟨hp,hq,hb,hb'⟩,rfl⟩
    exact ⟨p,hp,q,hq,1-b,b,sub_nonneg.mpr hb',hb,by ring,rfl⟩
  rw [he]
  have hc : IsCompact C := hs.prod (ht.prod isCompact_Icc)
  exact hc.image (by unfold f;fun_prop)

theorem compact_finite_hull {I : Set ℕ} {S : ℕ → Set Point} (hi : I.Finite)
    (hs : ∀ j ∈ I, (S j).Nonempty ∧ IsCompact (S j) ∧ Convex ℝ (S j)) :
    IsCompact (convexHull ℝ (⋃ j ∈ I, S j)) := by
  induction I,hi using Set.Finite.induction_on with
  | empty => simp
  | @insert i I h _ ih =>
    obtain ⟨hn,hc,hv⟩ := hs i (Set.mem_insert i I)
    rw [Set.biUnion_insert]
    by_cases hh : I.Nonempty
    · have hne : (⋃ j ∈ I, S j).Nonempty := by
        obtain ⟨j,hj⟩ := hh
        obtain ⟨x,hx⟩ := (hs j (Set.mem_insert_of_mem i hj)).1
        exact ⟨x,Set.mem_biUnion hj hx⟩
      rw [convexHull_union hn hne,hv.convexHull_eq]
      exact compact_join hc (ih fun j hj => hs j (Set.mem_insert_of_mem i hj))
    simpa [Set.not_nonempty_iff_eq_empty.mp hh,hv.convexHull_eq] using hc

def hull (F : ℕ → Rows 2) (k l : ℕ) : Rows 2 :=
  fun i => convexHull ℝ (⋃ j ∈ Set.Icc k l, F j i)

theorem hull_mem (ht : t ∈ Set.Icc k l) (hp : p ∈ F t i) : p ∈ hull F k l i :=
  subset_convexHull ℝ _ (Set.mem_biUnion ht hp)

theorem hull_one (hk : k ≤ l) (i) : F k i ⊆ hull F k l i :=
  fun _ => hull_mem (F := F) ⟨le_rfl,hk⟩

theorem hull_sub (hc : Convex ℝ S) (h : ∀ j ∈ Set.Icc k l, F j i ⊆ S) : hull F k l i ⊆ S :=
  convexHull_min (Set.iUnion₂_subset h) hc

theorem hull_axis (hk : k ≤ l) (hc : IsCompact (F k i)) (hv : Convex ℝ (F k i))
    (hn : (F k i).Nonempty)
    (h : ∀ j ∈ Set.Icc k l, ∀ p ∈ F j i, p ⬝ᵥ x ∈ evals (F k i) x) :
    evals (hull F k l i) x = evals (F k i) x := by
  refine Set.Subset.antisymm ?_ (Set.image_mono (hull_one hk i))
  let g : Point →ₗ[ℝ] ℝ := ⟨⟨fun p => p ⬝ᵥ x,fun p q => add_dotProduct p q x⟩,
    fun c p => smul_dotProduct c p x⟩
  have hs : Convex ℝ (evals (F k i) x) := by
    rw [eval_interval hn hc hv];exact convex_Icc _ _
  have hu : hull F k l i ⊆ g ⁻¹' evals (F k i) x :=
    hull_sub (hs.linear_preimage g) h
  rintro _ ⟨p,hp,rfl⟩
  exact hu hp

