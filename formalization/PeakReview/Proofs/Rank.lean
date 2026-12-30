module

public import PeakReview.Proofs.EliminateColumn

/-! The computed integral elimination rank is the dimension of the real span. -/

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

theorem rank_step (hu : u ∈ V) (hi : u i ≠ 0) :
    finrank ℝ (space (V.map (reduce i u))) + 1 = finrank ℝ (space V) := by
  let S := space (V.map (reduce i u))
  have hz : S ≤ LinearMap.ker (form (atom i)) := by
    apply space_le.mpr
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [LinearMap.mem_ker,at_atom,realVec_at,reduce_pivot,Int.cast_zero]
  have hh : realVec u ∉ S := by
    intro h
    have he := LinearMap.mem_ker.mp (hz h)
    rw [at_atom,realVec_at] at he
    exact hi (Int.cast_eq_zero.mp he)
  have hn : realVec u ≠ 0 := fun h => hh (h.symm ▸ S.zero_mem)
  have hd : Disjoint S (ℝ ∙ realVec u) := disjoint_span_singleton.mpr (fun h => (hh h).elim)
  have he := finrank_sup_add_finrank_inf_eq S (ℝ ∙ realVec u)
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hn] at he
  unfold S at he
  rw [span_reduced hu hi] at he
  exact he.symm

def advance (r : ℕ × List (HVec n)) (i : Fin n) : ℕ × List (HVec n) :=
  match r.2.find? (fun v => v i != 0) with
  | none => r
  | some u => (r.1+1,tabulateH (r.2.map (reduce i u)))

theorem rank_loop (cols : List (Fin n)) (k : ℕ) (V : List (HVec n))
    (h : ∀ x ∈ V, ∀ j ∉ cols, x j = 0) :
    (cols.foldl advance (k,V)).1 = k + finrank ℝ (space V) := by
  induction cols generalizing k V with
  | nil =>
    have hv : space V = ⊥ := by
      apply eq_bot_iff.mpr
      refine space_le.mpr (fun x hx => ?_)
      rw [Submodule.mem_bot,show x = 0 from funext (fun j => h x hx j (by simp)),real_zero]
    simp [hv]
  | cons i l ih =>
    rw [List.foldl_cons]
    dsimp only [advance]
    split
    · next he =>
      apply ih
      intro x hx j hj
      by_cases hi : j = i
      · subst j;simpa using List.find?_eq_none.mp he x hx
      exact h x hx j (by simp [hi,hj])
    next u he =>
      have hu := List.mem_of_find?_eq_some he
      have hi : u i ≠ 0 := by simpa using List.find?_some he
      rw [tabulate,ih]
      · rw [←rank_step hu hi];omega
      intro y hy j hj
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      by_cases h₁ : j = i
      · subst j;exact reduce_pivot ..
      have h₂ : j ∉ i::l := by simp [h₁,hj]
      exact reduce_zero (h x hx j h₂) (h u hu j h₂)

theorem rank_eq (V : List (HVec n)) : rankH V = finrank ℝ (space V) := by
  have h := rank_loop (List.finRange n) 0 V (by simp)
  rw [zero_add] at h
  exact h

theorem rank_null (P : List (HVec n)) : rankH P + finrank ℝ (nulls P) = n :=
  by rw [rank_eq,null_rank]

theorem rank_le (V : List (HVec n)) : rankH V ≤ V.length := (rank_eq V).le.trans (space_card _)

