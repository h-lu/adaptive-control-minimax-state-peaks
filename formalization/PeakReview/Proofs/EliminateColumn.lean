module

public import PeakReview.Proofs.VertexSpan

/-! Column elimination preserves the old span after adjoining the pivot row. -/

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

theorem tabulate (V : List (HVec n)) : tabulateH V = V := by
  unfold tabulateH
  rw [List.map_map]
  conv => rhs;rw [←List.map_id V]
  apply List.map_congr_left
  intro v _
  ext i
  simp

def reduce (i : Fin n) (u x : HVec n) :=
  if x i = 0 then x else primH (hscale (u i) x - hscale (x i) u)

theorem prim_mem : realVec (primH x) ∈ S ↔ realVec x ∈ S := by
  obtain ⟨c,hc,he⟩ := primitive x
  constructor
  · intro h;rw [he];exact S.smul_mem c h
  intro h
  rw [he] at h
  simpa only [inv_smul_smul₀ hc.ne'] using S.smul_mem c⁻¹ h

theorem reduce_mem (hu : realVec u ∈ S) (hi : u i ≠ 0) :
    realVec (reduce i u x) ∈ S ↔ realVec x ∈ S := by
  unfold reduce
  split
  · rfl
  rw [prim_mem,minus,scaled,scaled]
  have hh := S.smul_mem (x i:ℝ) hu
  constructor
  · intro h
    have hv := S.add_mem h hh
    rw [sub_add_cancel] at hv
    have hn : (u i:ℝ) ≠ 0 := by exact_mod_cast hi
    simpa only [inv_smul_smul₀ hn] using S.smul_mem (u i:ℝ)⁻¹ hv
  exact fun h => S.sub_mem (S.smul_mem _ h) hh

theorem prim_zero (h : x k = 0) : primH x k = 0 := by
  obtain ⟨c,hc,he⟩ := primitive x
  have hh := congrFun he k
  simp only [Pi.smul_apply,smul_eq_mul,realVec_at,h,Int.cast_zero] at hh
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hc.ne')

theorem reduce_zero (h : x k = 0) (hu : u k = 0) : reduce i u x k = 0 := by
  unfold reduce
  split
  · exact h
  exact prim_zero (by simp [hscale,h,hu])

theorem reduce_pivot (x u : HVec n) (i) : reduce i u x i = 0 := by
  unfold reduce
  split
  · assumption
  exact prim_zero (by simp [hscale,mul_comm])

theorem span_reduced (hu : u ∈ V) (hi : u i ≠ 0) :
    space (V.map (reduce i u)) ⊔ ℝ ∙ realVec u = space V := by
  have hv := to_space hu
  refine le_antisymm (sup_le ?_ ((span_singleton_le_iff_mem ..).mpr hv)) ?_
  · rw [space_le]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (reduce_mem hv hi).mpr (to_space hx)
  rw [space_le]
  intro x hx
  exact (reduce_mem (show realVec u ∈ space (V.map (reduce i u)) ⊔ ℝ ∙ realVec u from
    Submodule.mem_sup_right (mem_span_singleton_self _)) hi).mp
    (Submodule.mem_sup_left (to_space (List.mem_map.mpr ⟨x,hx,rfl⟩)))

