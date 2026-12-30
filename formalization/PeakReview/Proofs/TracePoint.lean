module

public import PeakReview.Proofs.UniqueVertices

/-! New homogeneous vertices satisfy the retained constraints and lie in the cutting plane. -/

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

theorem trace_eval (f u v : HVec n) : realVec (trace f u v) =
    form f (realVec u) • realVec v - form f (realVec v) • realVec u := by
  rw [trace,minus,scaled,scaled,at_vertex,at_vertex]

theorem trace_pos (hu : 0 < u i) (hv : 0 < v i) (hu' : 0 < hdProd f u) (hv' : hdProd f v < 0) :
    0 < trace f u v i :=
  sub_pos.mpr (lt_trans (mul_neg_of_neg_of_pos hv' hu) (mul_pos hu' hv))

theorem trace_mem (hu : realVec u ∈ S) (hv : realVec v ∈ S) :
    realVec (primH (trace f u v)) ∈ S ⊓ LinearMap.ker (form f) := by
  rw [prim_mem,trace_eval,Submodule.mem_inf]
  refine ⟨S.sub_mem (S.smul_mem _ hv) (S.smul_mem _ hu),?_⟩
  rw [LinearMap.mem_ker,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]

theorem trace_feasible (hu : feasible P (realVec u)) (hv : feasible P (realVec v))
    (hu' : 0 < hdProd f u) (hv' : hdProd f v < 0) :
    feasible (P++[f]) (realVec (primH (trace f u v))) := by
  have hk := trace_mem (f := f) (S := ⊤) (Submodule.mem_top : realVec u ∈ (⊤ : Submodule ℝ _))
    (Submodule.mem_top : realVec v ∈ (⊤ : Submodule ℝ _))
  refine feasible_append.mpr ⟨?_,(LinearMap.mem_ker.mp hk.2).ge⟩
  obtain ⟨c,hc,he⟩ := primitive (trace f u v)
  intro g hg
  apply nonneg_of_mul_nonneg_right _ hc
  rw [←smul_eq_mul,←map_smul,←he,trace_eval,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine sub_nonneg.mpr (le_trans (b := 0) ?_ ?_)
  · exact mul_nonpos_of_nonpos_of_nonneg (by rw [at_vertex];exact_mod_cast hv'.le) (hu g hg)
  exact mul_nonneg (by rw [at_vertex];exact_mod_cast hu'.le) (hv g hg)

theorem Solid.step_ok (h : Solid i P V) (hx : x ∈ stepVerts P V f) :
    0 < x i ∧ normalized x ∧ feasible (P++[f]) (realVec x) := by
  rcases step_mem.mp hx with ⟨hv,hf⟩|⟨u,hu,hu',v,hv,hv',_,rfl⟩
  · exact ⟨h.positive _ hv,h.primitive _ hv,feasible_append.mpr
      ⟨h.admissible _ hv,by rw [at_vertex];exact_mod_cast hf⟩⟩
  have hp := trace_pos (h.positive _ hu) (h.positive _ hv) hu' hv'
  exact ⟨primitive_pos hp,normalized_prim hp,
    trace_feasible (h.admissible _ hu) (h.admissible _ hv) hu' hv'⟩

theorem hd_zero : hdProd u f = 0 ↔ form f (realVec u) = 0 := by
  rw [←Int.cast_eq_zero (α := ℝ),hdot,dotProduct_comm,value]

theorem scale_form {c : ℝ} (ha : 0 < c) (hh : c • realVec u = p) :
    hdProd u f = 0 ↔ form f p = 0 := by
  rw [hd_zero,←hh,map_smul,smul_eq_mul,mul_eq_zero]
  simp [ha.ne']

