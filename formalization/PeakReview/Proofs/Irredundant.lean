module

public import PeakReview.Proofs.FaceSpan

/-! Select a minimal family of inequalities on the nonnegative-height slice of a face. -/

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

def enough (i : Fin n) (S : Submodule ℝ (Vec n)) (P Q : List (HVec n)) :=
  ∀ p ∈ S, 0 ≤ p i → feasible Q p → feasible P p

structure Essential (i : Fin n) (S : Submodule ℝ (Vec n)) (P Q : List (HVec n)) : Prop where
  sub : Q ⊆ P
  force : enough i S P Q
  expose : ∀ f ∈ Q, ∃ p ∈ S, 0 ≤ p i ∧ form f p < 0 ∧ ∀ g ∈ Q, g ≠ f → 0 ≤ form g p

theorem essential (i : Fin n) (S : Submodule ℝ (Vec n)) (P : List (HVec n)) :
    ∃ Q, Essential i S P Q := by
  let A := fun k => ∃ Q ⊆ P, Q.length = k ∧ enough i S P Q
  have hh : ∃ k, A k := ⟨P.length,P,fun _ h => h,rfl,fun _ _ _ h => h⟩
  obtain ⟨Q,hQ,he,hf⟩ := Nat.find_spec hh
  refine ⟨Q,hQ,hf,?_⟩
  intro f h
  let R := Q.filter (fun g => decide (g ≠ f))
  have hr : R.Sublist Q := List.filter_sublist
  have hlt : R.length < Q.length := by
    by_contra! hn
    have hg := List.filter_eq_self.mp (hr.eq_of_length_le hn) f h
    simp at hg
  have hn : ¬enough i S P R :=
    fun hm => Nat.find_min hh (hlt.trans_eq he) ⟨R,List.Subset.trans hr.subset hQ,rfl,hm⟩
  unfold enough at hn
  push Not at hn
  obtain ⟨p,hp,hi,hg,hp'⟩ := hn
  have hv (g) (h₁ : g ∈ Q) (h₂ : g ≠ f) := hg g (List.mem_filter.mpr ⟨h₁,decide_eq_true h₂⟩)
  refine ⟨p,hp,hi,?_,hv⟩
  by_contra! h₀
  apply hp' (hf p hp hi ?_)
  intro g h₁
  by_cases h₂ : g = f
  · rwa [h₂]
  exact hv g h₁ h₂

theorem Essential.strict (H : Essential i (tight P q) P Q) (hq : feasible P q)
    (hf : f ∈ Q) : 0 < form f q := by
  obtain ⟨y,hy,_,hneg,_⟩ := H.expose f hf
  exact (hq _ (H.sub hf)).lt_of_ne fun he => hneg.ne (mem_tight.mp hy f (H.sub hf) he.symm)

theorem Essential.nonneg (H : Essential i S P Q) (hp : p ∈ S) (hi : 0 < p i)
    (hq : feasible Q p) (hr : r ∈ S) (ht : r ∈ tight Q p)
    (hf : f ∈ P) (he : form f p = 0) : 0 ≤ form f r := by
  obtain ⟨a,ha,hv,hi'⟩ := shift hq hi ht
  have hh := H.force _ (S.add_mem hp (S.smul_mem _ hr)) hi'.le hv f hf
  rw [map_add,map_smul,he,zero_add,smul_eq_mul] at hh
  exact nonneg_of_mul_nonneg_right hh ha

theorem Essential.tight_on (H : Essential i S P Q) (hp : p ∈ S) (hi : 0 < p i)
    (hq : feasible Q p) (hr : r ∈ S) (ht : r ∈ tight Q p) : r ∈ tight P p := by
  apply mem_tight.mpr
  intro f hf he
  have h₁ := H.nonneg hp hi hq hr ht hf he
  have h₂ := H.nonneg hp hi hq (S.neg_mem hr) ((tight Q p).neg_mem ht) hf he
  rw [map_neg,neg_nonneg] at h₂
  exact le_antisymm h₂ h₁

