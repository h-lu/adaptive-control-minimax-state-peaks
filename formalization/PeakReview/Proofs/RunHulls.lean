module

public import PeakReview.Proofs.Region

/-! A short nested family of convex hulls reproduces every prediction interval. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Blocks

open Store

variable {r : Run} {v f : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool}

def row (r : Run) (t : ℕ) := (r.atTime t).F
def input (r : Run) (t : ℕ) := (r.atTime t).u

theorem maintained (hc : ∀ j ∈ Set.Icc k l, (r.atTime j).phase = .centering)
    (ht : t ∈ Set.Ico k l) : mode r t = .follow :=
  next_center (hc _ ⟨ht.1,ht.2.le⟩) (hc _ ⟨Nat.le_succ_of_le ht.1,ht.2⟩)

theorem full_sub (hb : r.bounded = false)
    (hc : ∀ j ∈ Set.Icc k l, (r.atTime j).phase = .centering)
    (ht : t ∈ Set.Icc k l) (i) : (r.atTime t).F i ⊆ (r.atTime k).F i := by
  simpa only [region,hb,Bool.false_eq_true,ite_false] using region_later hc ht i

theorem archived (hr : r.valid) (hl : l ≤ k+3)
    (hc : ∀ j ∈ Set.Icc k l, (r.atTime j).phase = .centering) :
    Archive (row r) r.x (input r) r.A k l := by
  refine ⟨fun t _ => retained hr t,fun t _ i => shapes hr t i,
    fun t ht => action hr (hc _ ht),?_⟩
  rintro j ⟨hj,hj'⟩ t ⟨ht,ht'⟩ i p hp
  unfold row at hp ⊢
  unfold input
  cases hb : r.bounded
  · have hc' : ∀ a ∈ Set.Icc (j+1) l, (r.atTime a).phase = .centering :=
      fun a ha => hc _ ⟨by have := ha.1;omega,ha.2⟩
    have he := full_sub hb hc' ⟨ht,ht'⟩ i hp
    rw [complete_follow hb (maintained hc ⟨hj,hj'⟩)] at he
    exact ⟨eval_mem he.1 _,he.2⟩
  rw [mem_rows hb] at hp
  have hf := retained hr j
  rw [mem_rows hb] at hf
  have h := record_next (M := mem r) (X := r.x) (k := j) (t := t) (i := i)
    (fun a ha => follow_record hb (maintained hc
      ⟨hj.trans ha.1,ha.2.trans_le ht'⟩)) ht (by omega) (pop_of_fits hf) hp
  rw [mem_z hb,mem_u hb,←mem_rows hb] at h
  exact h

theorem hulls : Claim.hulls := by
  intro r hr k l hk hl hc
  have h := archived hr hl hc
  exact ⟨fun _ ht => ⟨h.true_row ht,h.action ht,fun i =>
    ⟨(h.shapes ht i).1,(h.shapes ht i).2,h.interval ht i⟩⟩,
    surround hr hk hc,fun _ ht => h.subset ht⟩

theorem in_hull (ht : t ∈ Set.Icc k l) (hp : p ∈ (r.atTime t).F i) : p ∈ r.hull k l i :=
  hull_mem (F := row r) ht hp

theorem hulls_shrink (hr : r.valid) (hl : l ≤ k+3)
    (hc : ∀ j ∈ Set.Icc k l, (r.atTime j).phase = .centering)
    (ht : t ∈ Set.Ico k l) (i) :
    r.hull (t+1) l i ⊆ update (r.hull t l) (r.x t) (r.x (t+1)-(r.atTime t).u) i :=
  (archived hr hl hc).subset ht i

