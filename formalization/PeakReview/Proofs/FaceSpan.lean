module

public import PeakReview.Proofs.Kept

/-! The rank test on a face agrees with the dimension of its active subspace. -/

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

theorem shift_pos (a b : ℝ) (ha : 0 < a) : ∀ᶠ t : ℝ in 𝓝 0, 0 < a + t*b :=
  continuousAt_const.eventually_lt (continuousAt_const.add
    (continuousAt_id.mul continuousAt_const)) (by simpa using ha)

theorem shift (hp : feasible P p) (hi : 0 < p i) (hr : r ∈ tight P p) :
    ∃ a : ℝ, 0 < a ∧ feasible P (p+a • r) ∧ 0 < (p+a • r) i := by
  have hh : ∀ᶠ a : ℝ in 𝓝 0, feasible P (p+a • r) := by
    apply (eventually_all_finite (I := {f | f ∈ P}) P.finite_toSet).mpr
    intro f hf
    rcases (hp f hf).eq_or_lt with he|he
    · exact Eventually.of_forall (fun a => by
        rw [map_add,map_smul,mem_tight.mp hr f hf he.symm,smul_zero,add_zero,he])
    filter_upwards [shift_pos _ (form f r) he] with a ha
    rw [map_add,map_smul];exact ha.le
  have h : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ feasible P (p+a • r) ∧ 0 < (p+a • r) i :=
    Eventually.and (self_mem_nhdsWithin : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a)
      ((hh.and (shift_pos _ (r i) hi)).filter_mono nhdsWithin_le_nhds)
  exact h.exists

theorem nested_tight (h : p ∈ tight P q) : tight P p ≤ tight P q := by
  intro r hr
  exact mem_tight.mpr (fun f hf he => mem_tight.mp hr f hf (mem_tight.mp h f hf he))

structure Face (i : Fin n) (P V W : List (HVec n)) (S : Submodule ℝ (Vec n)) : Prop where
  solid : Solid i P V
  witness : ∃ q, feasible P q ∧ 0 < q i ∧ tight P q = S
  nodup : W.Nodup
  vertices : ∀ u, u ∈ W ↔ u ∈ V ∧ realVec u ∈ S

namespace Face

theorem covers (H : Face i P V W S) (hp : feasible P p) (hi : 0 ≤ p i) (hs : p ∈ S) :
    Hull W p := by
  obtain ⟨q,_,_,rfl⟩ := H.witness
  exact H.solid.generate hp hi (fun v hv ht => (H.vertices _).mpr ⟨hv,nested_tight hs ht⟩)

theorem span_eq (H : Face i P V W S) : space W = S := by
  apply le_antisymm (space_le.mpr (fun u hu => ((H.vertices u).mp hu).2))
  obtain ⟨q,hq,hq₀,rfl⟩ := H.witness
  intro r hr
  obtain ⟨a,ha,hp,hi⟩ := shift hq hq₀ hr
  have hh := (H.covers hp hi.le ((tight P q).add_mem (self_mem ..) ((tight P q).smul_mem a hr))).span
  have hu := (space W).sub_mem hh (H.covers hq hq₀.le (self_mem ..)).span
  rw [add_sub_cancel_left] at hu
  exact unscale_mem ha hu

theorem rank (H : Face i P V W S) : rankH W = finrank ℝ S := by rw [rank_eq,H.span_eq]

theorem in_list (H : Face i P V W S) (hu : u ∈ W) : u ∈ V := ((H.vertices _).mp hu).1
theorem in_span (H : Face i P V W S) (hu : u ∈ W) : realVec u ∈ S := ((H.vertices _).mp hu).2

theorem short (H : Face i P V W S) (hd : finrank ℝ S = 1) : W.length = 1 := by
  have he : ∀ u ∈ W, ∀ v ∈ W, u = v := by
    intro u hu v hv
    obtain ⟨c,hc,he⟩ := collinear_pos hd (H.in_span hu) (H.solid.height (H.in_list hu))
      (H.in_span hv) (H.solid.height (H.in_list hv))
    exact unique_ray (H.solid.primitive _ (H.in_list hu)) (H.solid.primitive _ (H.in_list hv)) hc he
  have hh := rank_le W
  rw [H.rank,hd] at hh
  have hn := H.nodup
  match W with
  | [] => simp at hh
  | [_] => rfl
  | u::v::l =>
    exact ((List.nodup_cons.mp hn).1 (List.mem_cons.mpr
      (.inl (he u (List.mem_cons_self ..) v (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))).elim

