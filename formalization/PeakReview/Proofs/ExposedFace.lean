module

public import PeakReview.Proofs.Irredundant

/-! Each essential inequality cuts out a face of codimension one. -/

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

def facet (W : List (HVec n)) (f : HVec n) := W.filter (fun v => hdProd f v == 0)

theorem facet_mem : u ∈ facet W f ↔ u ∈ W ∧ form f (realVec u) = 0 := by
  rw [facet,List.mem_filter,beq_iff_eq,at_vertex,Int.cast_eq_zero]

theorem Essential.section (H : Essential i (tight P q) P Q) (hq : feasible P q)
    (hi : 0 < q i) (hf : f ∈ Q) :
    ∃ p, feasible P p ∧ 0 < p i ∧ tight P p = tight P q ⊓ LinearMap.ker (form f) := by
  obtain ⟨y,hy,hy₀,hneg,hy'⟩ := H.expose f hf
  have hh := H.strict hq hf
  let p := (-form f y) • q + form f q • y
  have hm : p ∈ tight P q :=
    (tight P q).add_mem ((tight P q).smul_mem _ (self_mem ..)) ((tight P q).smul_mem _ hy)
  have hp : 0 < p i :=
    add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hneg) hi) (mul_nonneg hh.le hy₀)
  have he : form f p = 0 := by
    unfold p
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  have hg (g) (hg : g ∈ Q) (hne : g ≠ f) : 0 < form g p := by
    unfold p
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hneg) (H.strict hq hg))
      (mul_nonneg hh.le (hy' g hg hne))
  have hc : feasible Q p := by
    intro g h
    rcases eq_or_ne g f with rfl|hn
    · exact he.ge
    exact (hg g h hn).le
  refine ⟨p,H.force _ hm hp.le hc,hp,le_antisymm (le_inf (nested_tight hm) ?_) ?_⟩
  · exact fun r hr => mem_tight.mp hr _ (H.sub hf) he
  intro r hr
  apply H.tight_on hm hp hc hr.1
  apply mem_tight.mpr
  intro g h h₀
  rcases eq_or_ne g f with rfl|hne
  · exact hr.2
  exact ((hg g h hne).ne' h₀).elim

theorem Face.cut (H : Face i P V W S) (E : Essential i S P Q) (hf : f ∈ Q) :
    Face i P V (facet W f) (S ⊓ LinearMap.ker (form f)) ∧
    finrank ℝ S = finrank ℝ ↥(S ⊓ LinearMap.ker (form f)) + 1 := by
  obtain ⟨q,hq,hi,rfl⟩ := H.witness
  refine ⟨⟨H.solid,E.section hq hi hf,H.nodup.filter _,?_⟩,
    cut_exact (self_mem ..) _ (E.strict hq hf).ne'⟩
  intro u
  rw [facet_mem,H.vertices,Submodule.mem_inf,LinearMap.mem_ker,and_assoc]

