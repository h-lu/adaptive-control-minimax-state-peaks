module

public import PeakReview.Proofs.ClipSolid

/-! A strict interior witness prevents the iterative clipping routine from discarding the cell. -/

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

theorem Preserves.all {s : DomainCell n} (h : Preserves i p q s)
    (hq : 0 ≤ q i) (hp : feasible P p) (hf : ∀ f ∈ P, f ≠ 0 → 0 < form f q) :
    ∃ s', clipAll s P = some s' ∧ Preserves i p q s' := by
  induction P generalizing s with
  | nil => exact ⟨_,rfl,h⟩
  | cons f P ih =>
    obtain ⟨t,ht,h'⟩ := h.next hq (hp _ (List.mem_cons_self ..)) (hf f (List.mem_cons_self ..))
    obtain ⟨s',he,hs⟩ := ih h' (fun g hg => hp g (List.mem_cons_of_mem _ hg))
      (fun g hg => hf g (List.mem_cons_of_mem _ hg))
    refine ⟨s',?_,hs⟩
    rw [clipAll,List.foldlM_cons,ht]
    exact he

theorem initial {d : ℕ} {p q : Vec (d+1)} (hq : q (Fin.last d) = 1)
    (hint : ∀ j : Fin d, 0 < q j.castSucc ∧ q j.castSucc < 1)
    (hp : p (Fin.last d) = 1) (hb : ∀ j : Fin d, p j.castSucc ∈ Set.Icc (0 : ℝ) 1) :
    Preserves (Fin.last d) p q (startCube d) := by
  have hh := UnitCube.interior hq hint
  refine ⟨UnitCube.solid _,UnitCube.box.mpr (by rw [hp];exact hb),fun f hf => (hh f hf).le,?_⟩
  exact eq_top_iff.mpr (fun r _ => mem_tight.mpr (fun f hf he => ((hh f hf).ne' he).elim))

