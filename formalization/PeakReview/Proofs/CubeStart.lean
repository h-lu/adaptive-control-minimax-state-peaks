module

public import PeakReview.Proofs.CubeBits

/-! Feasibility and active directions of the homogeneous unit cube. -/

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

namespace UnitCube

variable {d : ℕ} {p q : Vec (d+1)} {u : HVec (d+1)} {j : Fin d}

theorem upper (p : Vec (d+1)) (j : Fin d) :
    form (atom (Fin.last d) - atom j.castSucc) p = p (Fin.last d) - p j.castSucc := by
  rw [value,minus,sub_dotProduct,←value,←value,at_atom,at_atom]

theorem axes (c : HVec (d+1) → Prop) :
    (∀ f ∈ (startCube d).planes, c f) ↔
    (∀ j : Fin d, c (atom j.castSucc)) ∧
    (∀ j : Fin d, c (atom (Fin.last d)-atom j.castSucc)) := by
  simp [startCube,or_imp,forall_and]

theorem box : feasible (startCube d).planes p ↔
    ∀ j : Fin d, 0 ≤ p j.castSucc ∧ p j.castSucc ≤ p (Fin.last d) := by
  rw [feasible,axes,forall_and]
  simp only [at_atom,upper,sub_nonneg]

theorem bounds (d : ℕ) : bounded (startCube d).planes (Fin.last d) := by
  intro p hp hi
  ext i
  induction i using Fin.lastCases with
  | last => exact hi
  | cast j =>
    obtain ⟨hl,hu⟩ := box.mp hp j
    exact le_antisymm (hu.trans hi.le) hl

theorem free (h₁ : p j.castSucc ≠ 0) (h₂ : p j.castSucc ≠ p (Fin.last d)) :
    realVec (atom j.castSucc) ∈ tight (startCube d).planes p := by
  rw [mem_tight,axes]
  constructor
  · intro k
    rw [at_atom,at_atom]
    by_cases he : j = k
    · subst k;exact fun h => (h₁ h).elim
    simp [atom,he]
  intro k
  rw [upper,upper]
  by_cases he : j = k
  · subst k;exact fun h => (h₂ (sub_eq_zero.mp h).symm).elim
  simp [atom,he]

theorem solid (d : ℕ) : Solid (Fin.last d) (startCube d).planes (startCube d).verts := by
  refine ⟨bounds d,nodup d,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨k,_,rfl⟩ := mem.mp hv
    rw [denominator];decide
  · intro v hv
    obtain ⟨k,_,rfl⟩ := mem.mp hv
    exact normalized_at_one denominator
  · intro v hv
    obtain ⟨k,_,rfl⟩ := mem.mp hv
    apply box.mpr
    intro j
    rw [realVec_at,realVec_at,denominator,value_at]
    split <;> norm_num
  intro p _ hi ht
  refine realize hi (fun j => ?_)
  by_contra! h
  have he := zero_of_dim ht (self_mem ..) hi (free h.1 h.2) (by simp [atom])
  have hi' := congrFun he j.castSucc
  simp [atom] at hi'

theorem interior (hi : p (Fin.last d) = 1)
    (hp : ∀ j : Fin d, 0 < p j.castSucc ∧ p j.castSucc < 1) :
    ∀ f ∈ (startCube d).planes, 0 < form f p := by
  rw [axes]
  simp only [at_atom,upper,hi,sub_pos]
  exact ⟨fun j => (hp j).1,fun j => (hp j).2⟩

