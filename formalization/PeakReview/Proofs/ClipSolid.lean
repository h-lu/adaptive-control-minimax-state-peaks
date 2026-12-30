module

public import PeakReview.Proofs.CrossEdge

/-! Preservation of extreme rays, real feasibility and full dimension through one clipping step. -/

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

theorem Solid.step (h : Solid i P V) (f : HVec n) : Solid i (P++[f]) (stepVerts P V f) := by
  refine ⟨fun p hp => h.compact p (feasible_append.mp hp).1, step_nodup ..,
    fun _ hv => (h.step_ok hv).1,fun _ hv => (h.step_ok hv).2.1,fun _ hv => (h.step_ok hv).2.2,?_⟩
  intro p hp hi hd
  obtain ⟨hp',hf⟩ := feasible_append.mp hp
  have hl := dim_pos (self_mem P p) (nonzero_coord hi)
  rcases hl.eq_or_lt with hl|hl
  · obtain ⟨v,hv,a,ha,he⟩ := h.extreme p hp' hi hl.symm
    have hh : 0 ≤ hdProd f v := by
      rw [←he,map_smul,smul_eq_mul,at_vertex] at hf
      exact_mod_cast (nonneg_of_mul_nonneg_right hf ha)
    exact ⟨v,step_mem.mpr (.inl ⟨hv,hh⟩),a,ha,he⟩
  have hf' : form f p = 0 := by
    by_contra hn
    rw [tight_append,ite_eq_right hn] at hd
    omega
  have hd' : finrank ℝ (tight P p) = 2 := by
    rw [tight_append,ite_eq_left hf'] at hd
    have hu := cut_dim (tight P p) (form f)
    omega
  obtain ⟨w,hw,ht⟩ := h.edge hp' hi hf' hd hd'
  exact ⟨w,hw,collinear_pos hd ht (Int.cast_pos.mpr (h.step_ok hw).1) (self_mem ..) hi⟩

structure Preserves (i : Fin n) (p q : Vec n) (s : DomainCell n) : Prop where
  solid : Solid i s.planes s.verts
  point : feasible s.planes p
  witness : feasible s.planes q
  full : tight s.planes q = ⊤

theorem zero_form (p : Vec n) : form 0 p = 0 := by rw [value,real_zero,zero_dotProduct]

theorem Preserves.next {s : DomainCell n} (h : Preserves i p q s)
    (hq : 0 ≤ q i) (hp : 0 ≤ form f p) (hf : f ≠ 0 → 0 < form f q) :
    ∃ s', clipCell s f = some s' ∧ Preserves i p q s' := by
  unfold clipCell
  dsimp only
  split
  · exact ⟨_,rfl,h⟩
  next h₁ =>
    have hn : f ≠ 0 := by
      rintro rfl
      exact h₁ (List.all_eq_true.mpr (fun x _ => by simp [hdProd]))
    have hh := hf hn
    split
    · next h₂ =>
      have h₀ : form f q ≤ 0 := by
        refine (h.solid.covers h.witness hq).nonpos ?_
        intro v hv
        rw [at_vertex]
        exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h₂ v hv)
      exact (hh.not_ge h₀).elim
    refine ⟨⟨s.planes++[f],stepVerts s.planes s.verts f⟩,rfl,h.solid.step f,
      feasible_append.mpr ⟨h.point,hp⟩,feasible_append.mpr ⟨h.witness,hh.le⟩,?_⟩
    dsimp only
    rw [tight_append,ite_eq_right hh.ne',h.full]

