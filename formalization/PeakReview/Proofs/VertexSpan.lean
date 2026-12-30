module

public import PeakReview.Proofs.Primitive

/-! The real span of an integer vertex list and its annihilator. -/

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

def space (V : List (HVec n)) : Submodule ℝ (Vec n) :=
  span ℝ (realVec '' {x | x ∈ V})

theorem space_le : space V ≤ S ↔ ∀ x ∈ V, realVec x ∈ S := by
  rw [space,span_le]
  exact ⟨fun h x hx => h ⟨x,hx,rfl⟩,by intro h;rintro _ ⟨x,hx,rfl⟩;exact h _ hx⟩

theorem to_space (h : x ∈ V) : realVec x ∈ space V := space_le.mp le_rfl _ h

theorem space_mono (h : V ⊆ W) : space V ≤ space W :=
  space_le.mpr (fun _ hx => to_space (h hx))

theorem space_card (V : List (HVec n)) : finrank ℝ (space V) ≤ V.length := by
  let F := V.toFinset.image realVec
  have he : space V = span ℝ (F : Set (Vec n)) := by simp [space,F,List.coe_toFinset]
  rw [he]
  exact (finrank_span_finset_le_card F).trans (Finset.card_image_le.trans V.toFinset_card_le)

def pairing (x : Vec n) : Dual ℝ (Vec n) where
  toFun y := y ⬝ᵥ x
  map_add' a b := add_dotProduct a b x
  map_smul' a b := smul_dotProduct a b x

def form (x : HVec n) : Dual ℝ (Vec n) := pairing (realVec x)

theorem value (f : HVec n) (x : Vec n) : form f x = realVec f ⬝ᵥ x := dotProduct_comm x (realVec f)
theorem at_form (f : HVec n) (x : Vec n) : form f x = onForm f x := value f x
theorem at_vertex (f x : HVec n) : form f (realVec x) = (hdProd f x : ℝ) :=
  (value f _).trans (hdot f x).symm

theorem at_atom (x : Vec n) (i : Fin n) : form (atom i) x = x i := by
  simp [value,dotProduct,atom]

def pairEquiv (n : ℕ) : Vec n ≃ₗ[ℝ] Dual ℝ (Vec n) := by
  let F : Vec n →ₗ[ℝ] Dual ℝ (Vec n) :=
    { toFun := pairing
      map_add' := by intro a b;apply LinearMap.ext;intro x;exact dotProduct_add x a b
      map_smul' := by intro a b;apply LinearMap.ext;intro x;exact dotProduct_smul a x b }
  refine LinearEquiv.ofInjectiveOfFinrankEq F ?_ Subspace.dual_finrank_eq.symm
  intro x y he
  ext i
  have h := DFunLike.congr_fun he (realVec (atom i))
  change realVec (atom i) ⬝ᵥ x = realVec (atom i) ⬝ᵥ y at h
  rwa [←value,←value,at_atom,at_atom] at h

def nulls (P : List (HVec n)) := (space P).dualAnnihilator.comap (pairEquiv n).toLinearMap

theorem mem_nulls : p ∈ nulls P ↔ ∀ f ∈ P, form f p = 0 := by
  change pairing p ∈ (space P).dualAnnihilator ↔ _
  rw [mem_dualAnnihilator]
  change space P ≤ LinearMap.ker (pairing p) ↔ _
  rw [space_le]
  simp only [LinearMap.mem_ker,value]
  rfl

theorem null_rank (P : List (HVec n)) :
    finrank ℝ (space P) + finrank ℝ (nulls P) = n := by
  have he := ((pairEquiv n).submoduleMap (nulls P)).finrank_eq
  rw [nulls,Submodule.map_comap_eq_of_surjective (pairEquiv n).surjective] at he
  rw [nulls,he,Subspace.finrank_add_finrank_dualAnnihilator_eq]
  simp [Vec]

