module

public import PeakReview.Proofs.Rank

/-! Directions that preserve the equalities active at a point. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Poly

variable {x y z : HVec n} {s : Simplex n} {w p q : Vec n} {i j k : Fin n} {a b : ℝ}

open Module Submodule

variable {P Q V W : List (HVec n)} {S T : Submodule ℝ (Vec n)} {f u v : HVec n} {r t : Vec n}

def feasible (P : List (HVec n)) (p : Vec n) := ∀ f ∈ P, 0 ≤ form f p

def tight (P : List (HVec n)) (p : Vec n) := nulls (P.filter (fun f => decide (form f p = 0)))

theorem mem_tight : q ∈ tight P p ↔ ∀ f ∈ P, form f p = 0 → form f q = 0 := by
  simp only [tight,mem_nulls,List.mem_filter,decide_eq_true_eq,and_imp]

theorem self_mem (P : List (HVec n)) (p : Vec n) : p ∈ tight P p :=
  mem_tight.mpr (fun _ _ h => h)

theorem tight_append (P : List (HVec n)) (p : Vec n) (f : HVec n) :
    tight (P++[f]) p = if form f p = 0 then tight P p ⊓ LinearMap.ker (form f) else tight P p := by
  ext q
  split <;> next h =>
    simp only [mem_tight,List.mem_append,List.mem_singleton,or_imp,forall_and,forall_eq,
      Submodule.mem_inf,LinearMap.mem_ker,h];simp

theorem feasible_append :
    feasible (P++[f]) p ↔ feasible P p ∧ 0 ≤ form f p := by
  simp [feasible,or_imp,forall_and]

theorem cut_dim (S : Submodule ℝ (Vec n)) (φ : Dual ℝ (Vec n)) :
    finrank ℝ S ≤ finrank ℝ ↥(S ⊓ LinearMap.ker φ) + 1 := by
  have hh := finrank_sup_add_finrank_inf_eq S (LinearMap.ker φ)
  have hv := (S ⊔ LinearMap.ker φ).finrank_le
  have hr := φ.finrank_range_add_finrank_ker
  have h := (LinearMap.range φ).finrank_le
  rw [Module.finrank_self] at h
  omega

theorem cut_exact (hp : p ∈ S) (φ : Dual ℝ (Vec n)) (h : φ p ≠ 0) :
    finrank ℝ S = finrank ℝ ↥(S ⊓ LinearMap.ker φ) + 1 := by
  have hl : S ⊓ LinearMap.ker φ < S :=
    lt_of_le_not_ge inf_le_left (fun he => h ((he hp).2))
  exact le_antisymm (cut_dim ..) (Submodule.finrank_lt_finrank_of_lt hl)

theorem nonzero_coord (hp : 0 < p i) : p ≠ 0 := by
  rintro rfl
  exact (lt_irrefl _) hp

theorem dim_pos (hp : p ∈ S) (hn : p ≠ 0) : 1 ≤ finrank ℝ S := by
  have hh := Submodule.finrank_mono ((span_singleton_le_iff_mem ..).mpr hp)
  rwa [finrank_span_singleton hn] at hh

theorem collinear (h : finrank ℝ S = 1) (hp : p ∈ S) (hn : p ≠ 0) (hq : q ∈ S) :
    ∃ c : ℝ, c • p = q := by
  have he : ℝ ∙ p = S := eq_of_le_of_finrank_le ((span_singleton_le_iff_mem ..).mpr hp)
    (by rw [finrank_span_singleton hn,h])
  exact mem_span_singleton.mp (he.symm ▸ hq : q ∈ ℝ ∙ p)

theorem collinear_pos (h : finrank ℝ S = 1) (hp : p ∈ S) (hn : 0 < p i)
    (hq : q ∈ S) (hq' : 0 < q i) : ∃ c : ℝ, 0 < c ∧ c • p = q := by
  obtain ⟨c,rfl⟩ := collinear h hp (nonzero_coord hn) hq
  exact ⟨c,pos_of_mul_pos_left hq' hn.le,rfl⟩

theorem direction (h : 1 < finrank ℝ S) (i : Fin n) :
    ∃ v ∈ S, v i = 0 ∧ v ≠ 0 := by
  have hn : S ⊓ LinearMap.ker (form (atom i)) ≠ ⊥ := by
    intro he
    have hh := cut_dim S (form (atom i))
    rw [he,finrank_bot] at hh
    omega
  obtain ⟨v,⟨hv,he⟩,hn⟩ := (Submodule.ne_bot_iff _).mp hn
  exact ⟨v,hv,(at_atom v i).symm.trans he,hn⟩

