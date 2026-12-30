module

public import PeakReview.Proofs.TracePoint

/-! A new extreme ray comes from an edge recognized by the exact shared-plane rank test. -/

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

theorem shared {c e : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : r ∈ tight P p)
    (hc : 0 < c) (he : 0 < e) (hu : c • realVec u = p+a • r)
    (hv : e • realVec v = p-b • r) (hf : f ∈ P) :
    hdProd u f = 0 ∧ hdProd v f = 0 ↔ form f p = 0 := by
  rw [scale_form hc hu,scale_form he hv,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply (mul_eq_zero.mp (show (a+b)*form f p = 0 by
      linear_combination b*h₁ + a*h₂)).resolve_left (add_pos ha hb).ne'
  intro h
  simp [h,mem_tight.mp hr f hf h]

theorem edge_test {c e : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : r ∈ tight P p)
    (hc : 0 < c) (he : 0 < e) (hu : c • realVec u = p+a • r)
    (hv : e • realVec v = p-b • r) (hd : finrank ℝ (tight P p) = 2) :
    crossing P u v = true := by
  let L := P.filter fun f => hdProd u f == 0 && hdProd v f == 0
  have hl : nulls L = tight P p := by
    ext q
    simp only [mem_nulls,mem_tight,L,List.mem_filter,Bool.and_eq_true,beq_iff_eq,and_imp]
    exact forall_congr' fun f => forall_congr' fun hf => by
      rw [←shared ha hb hr hc he hu hv hf,and_imp]
  have hrank := rank_null L
  rw [hl,hd] at hrank
  have heq : rankH L = n-2 := by omega
  change (decide (n-2 ≤ L.length) && rankH L == n-2) = true
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨heq.ge.trans (rank_le L),heq⟩

theorem positive_direction (hr : 1 < finrank ℝ (tight P p)) (hi : 0 < p i)
    (hf : form f p = 0) (hd : finrank ℝ (tight (P++[f]) p) = 1) :
    ∃ r ∈ tight P p, r i = 0 ∧ 0 < form f r := by
  obtain ⟨r,ht,he,hn⟩ := direction hr i
  have hne : form f r ≠ 0 := by
    intro h
    apply hn
    apply zero_of_dim hd (self_mem ..) hi _ he
    rw [tight_append,ite_eq_left hf];exact ⟨ht,h⟩
  rcases hne.lt_or_gt with h|h
  · exact ⟨-r,(tight P p).neg_mem ht,by simp [he],by rwa [map_neg,neg_pos]⟩
  exact ⟨r,ht,he,h⟩

theorem Solid.edge (h : Solid i P V) (hp : feasible P p) (hi : 0 < p i)
    (hf : form f p = 0) (hd : finrank ℝ (tight (P++[f]) p) = 1)
    (hd' : finrank ℝ (tight P p) = 2) :
    ∃ w ∈ stepVerts P V f, realVec w ∈ tight (P++[f]) p := by
  obtain ⟨r,hr,hr₀,hrp⟩ := positive_direction (by omega) hi hf hd
  have hn : r ≠ 0 := fun he => hrp.ne' (by rw [he,map_zero])
  obtain ⟨a,ha,hap,hat⟩ := hit h.compact hp hr hr₀ hn
  obtain ⟨b,hb,hbp,hbt⟩ := opposite_hit h.compact hp hr hr₀ hn
  obtain ⟨u,hu,c,hc,hcu⟩ := h.one_dim hap (by rwa [keeps_coord _ _ _ hr₀]) hat hd'
  obtain ⟨v,hv,e,he,hev⟩ := h.one_dim hbp (by simpa [hr₀] using hi) hbt hd'
  have hu' : 0 < hdProd f u := by
    apply (Int.cast_pos (R := ℝ)).mp
    rw [←at_vertex]
    apply pos_of_mul_pos_right _ hc.le
    rw [←smul_eq_mul,←map_smul,hcu,map_add,hf,zero_add,map_smul,smul_eq_mul]
    exact mul_pos ha hrp
  have hv' : hdProd f v < 0 := by
    apply (Int.cast_lt_zero (R := ℝ)).mp
    rw [←at_vertex]
    apply neg_of_mul_neg_right _ he.le
    rw [←smul_eq_mul,←map_smul,hev,map_sub,hf,zero_sub,map_smul,smul_eq_mul,neg_neg_iff_pos]
    exact mul_pos hb hrp
  refine ⟨_,step_mem.mpr (.inr ⟨u,hu,hu',v,hv,hv',edge_test ha hb hr hc he hcu hev hd',rfl⟩),?_⟩
  rw [tight_append,ite_eq_left hf]
  exact trace_mem (unscale_mem hc (by rw [hcu];exact hat.le (self_mem ..)))
    (unscale_mem he (by rw [hev];exact hbt.le (self_mem ..)))

