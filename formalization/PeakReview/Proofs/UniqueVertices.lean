module

public import PeakReview.Proofs.CubeStart

/-! Membership and duplicate removal for the exact clipping algorithm. -/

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

theorem unique_loop {α : Type} {eq : α → α → Bool} (he : ∀ x y, eq x y = true ↔ x = y)
    (l r : List α) (hr : r.Nodup) :
    let out := l.foldl (fun r x => if r.any (eq x) then r else r ++ [x]) r
    out.Nodup ∧ ∀ a, a ∈ out ↔ a ∈ r ∨ a ∈ l := by
  induction l generalizing r with
  | nil => exact ⟨hr,by simp⟩
  | cons x l ih =>
    dsimp only [List.foldl_cons]
    have hh : r.any (eq x) = true ↔ x ∈ r := by simp [List.any_eq_true,he]
    split
    · next h =>
      obtain ⟨hn,hm⟩ := ih r hr
      refine ⟨hn,fun a => ?_⟩
      rw [hm,List.mem_cons]
      exact ⟨fun h => h.imp_right Or.inr,by
        rintro (h|rfl|h)
        · exact Or.inl h
        · exact Or.inl (hh.mp ‹_›)
        exact Or.inr h⟩
    next h =>
      have hn : (r++[x]).Nodup := List.concat_eq_append ▸ hr.concat (mt hh.mpr h)
      obtain ⟨hd,hm⟩ := ih _ hn
      refine ⟨hd,fun a => ?_⟩
      rw [hm,List.mem_append,List.mem_singleton,List.mem_cons,or_assoc]

theorem unique_spec {α : Type} {eq : α → α → Bool} (he : ∀ x y, eq x y = true ↔ x = y)
    (l : List α) : (uniqueBy eq l).Nodup ∧ ∀ a, a ∈ uniqueBy eq l ↔ a ∈ l := by
  simpa [uniqueBy] using unique_loop he l [] List.nodup_nil

theorem same_iff (x y : HVec n) : sameH x y = true ↔ x = y := by
  rw [sameH,beq_iff_eq,List.ofFn_injective.eq_iff]

theorem lists_iff (V W : List (HVec n)) : (V.map List.ofFn == W.map List.ofFn) = true ↔ V = W :=
  beq_iff_eq.trans (List.map_inj_right (fun _ _ h => List.ofFn_injective h))

def trace (f u v : HVec n) := hscale (hdProd f u) v - hscale (hdProd f v) u

def attach (P V : List (HVec n)) (f : HVec n) :=
  (V.filter fun x => decide (0 < hdProd f x)).flatMap fun x =>
    ((V.filter fun y => decide (hdProd f y < 0)).filter (crossing P x)).map
      fun y => primH (trace f x y)

def stepVerts (P V : List (HVec n)) (f : HVec n) :=
  (uniqueBy sameH ((V.filter fun x => decide (0 ≤ hdProd f x)) ++ tabulateH (attach P V f))).mergeSort
    (fun x y => !(List.ofFn y).lex (List.ofFn x))

theorem step_nodup (P V : List (HVec n)) (f : HVec n) : (stepVerts P V f).Nodup :=
  (List.mergeSort_perm ..).nodup_iff.mpr (unique_spec same_iff _).1

theorem step_mem : x ∈ stepVerts P V f ↔ (x ∈ V ∧ 0 ≤ hdProd f x) ∨
    (∃ u ∈ V, 0 < hdProd f u ∧ ∃ v ∈ V, hdProd f v < 0 ∧ crossing P u v = true ∧
      primH (trace f u v) = x) := by
  rw [stepVerts,(List.mergeSort_perm ..).mem_iff,(unique_spec same_iff _).2,tabulate]
  simp [attach,and_assoc,and_left_comm,and_comm]

