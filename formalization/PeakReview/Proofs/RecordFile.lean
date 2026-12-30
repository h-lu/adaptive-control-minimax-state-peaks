module

public import PeakReview.Proofs.Archive
public import PeakReview.Proofs.SmallFiles

/-! Reading the stored prediction and dropping a strip only after three later calls. -/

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

theorem newest (m : Memory) (v : Point) (i) (p : Point) (hn : (readRows m.files i).Nonempty) :
    inside ((recordStep m v).files i).first p ↔
      p ⬝ᵥ m.z ∈ evals (readRows m.files i) m.z ∧ |p ⬝ᵥ m.z-(v-m.u) i| ≤ 1 := by
  let S := readRows m.files i
  let I := evals S m.z
  change S.Nonempty at hn
  · change (max (sInf I) (v i-m.u i-1) ≤ p ⬝ᵥ m.z ∧
        p ⬝ᵥ m.z ≤ min (sSup I) (v i-m.u i+1)) ↔ p ⬝ᵥ m.z ∈ I ∧ _
    have he : I = Set.Icc (sInf I) (sSup I) := eval_interval hn (file_compact _) (file_convex _) _
    rw [max_le_iff,le_min_iff,Set.ext_iff.mp he (p ⬝ᵥ m.z),Set.mem_Icc,Pi.sub_apply,abs_le]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩;exact ⟨⟨h₁,h₃⟩,by constructor <;> linarith⟩
    rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨h₁,by linarith⟩,h₂,by linarith⟩

theorem record_fits (ha : fits (readRows m.files) A)
    (hs : ∀ i, inside (seen m.z (v i-m.u i)) (A i)) : fits (readRows (recordStep m v).files) A := by
  intro i
  refine ⟨(ha i).1,(newest _ _ _ _ (pop_of_fits ha i)).mpr ⟨eval_mem (ha i) _,seen_iff.mp (hs i)⟩,
    (ha i).2.1,(ha i).2.2.1⟩

theorem record_exact (h : ∀ i, (m.files i).third = blank) (hp : populated (readRows m.files))
    (v : Point) : readRows (recordStep m v).files = update (readRows m.files) m.z (v-m.u) := by
  ext i p
  constructor
  · intro he
    have hh := (newest m v i p (hp i)).mp he.2.1
    exact ⟨⟨he.1,he.2.2.1,he.2.2.2,by rw [h];exact blank_ok _⟩,hh.2⟩
  rintro ⟨hf,hg⟩
  exact ⟨hf.1,(newest _ _ _ _ (hp i)).mpr ⟨eval_mem hf _,hg⟩,hf.2.1,hf.2.2.1⟩

theorem record_next {M : ℕ → Memory} {X : ℕ → Point}
    (hm : ∀ j ∈ Set.Ico k t, M (j+1) = recordStep (M j) (X (j+1))) (hk : k < t) (ht : t ≤ k+3)
    (h : populated (readRows (M k).files)) (hp : p ∈ readRows (M t).files i) :
    p ⬝ᵥ (M k).z ∈ evals (readRows (M k).files i) (M k).z ∧
    |p ⬝ᵥ (M k).z - (X (k+1)-(M k).u) i| ≤ 1 := by
  apply (newest _ _ _ _ (h i)).mp
  have h₁ := hm k ⟨le_rfl,hk⟩
  rcases (by omega : t=k+1 ∨ t=k+2 ∨ t=k+3) with rfl|rfl|rfl
  · rw [h₁] at hp;exact hp.2.1
  · rw [hm (k+1) ⟨by omega,by omega⟩,h₁] at hp;exact hp.2.2.1
  rw [hm (k+2) ⟨by omega,by omega⟩,hm (k+1) ⟨by omega,by omega⟩,h₁] at hp
  exact hp.2.2.2

