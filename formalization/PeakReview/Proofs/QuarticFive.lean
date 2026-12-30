module

public import PeakReview.Proofs.HomogeneousSize
public import PeakReview.Proofs.CodeRing

/-! Separate the seventy possible quartic powers by an integer evaluation using 165 digit positions. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

def powers : List (Expn 5) :=
  (List.range 5).flatMap fun v =>
    (List.range (5-v)).flatMap fun u =>
      (List.range (5-v-u)).flatMap fun t =>
        (List.range (5-v-u-t)).map fun s =>
          ![4-v-u-t-s,s,t,u,v]

def places : Expn 5 := ![0,1,24,37,41]

def spot (e : Expn 5) := e 1 + 24*e 2 + 37*e 3 + 41*e 4

variable {e f : Expn 5} {p : SP 5}

theorem index_eq (e : Expn 5) : index places e = spot e := by
  simp [index,places,spot,Fin.sum_univ_five]

theorem contains (he : ∑ i, e i = 4) : e ∈ powers := by
  rw [Fin.sum_univ_five] at he
  apply List.mem_flatMap.mpr
  refine ⟨e 4,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨e 3,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨e 2,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  refine ⟨e 1,List.mem_range.mpr (by omega),?_⟩
  funext i
  fin_cases i <;> simp
  omega

theorem homogeneous (he : e ∈ powers) : ∑ i, e i = 4 := by
  simp only [powers,List.mem_flatMap,List.mem_map,List.mem_range] at he
  obtain ⟨v,hv,u,hu,t,ht,s,hs,rfl⟩ := he
  simp [Fin.sum_univ_five]
  omega

theorem bound (he : ∑ i, e i = 4) : index places e < 165 := by
  rw [Fin.sum_univ_five] at he
  rw [index_eq,spot]
  omega

set_option maxRecDepth 8192 in
theorem distinct : (powers.map spot).Nodup := by decide +kernel

theorem unique (he : ∑ i, e i = 4) (hf : ∑ i, f i = 4)
    (h : index places e = index places f) : e = f := by
  simp only [index_eq] at h
  exact List.inj_on_of_nodup_map distinct (contains he) (contains hf) h

abbrev base : ℕ := 2^96
abbrev packed (p : SP 5) := value base places p

theorem good {m : ℕ} (hp : Hom p 4 m) (hr : reduced p) (hm : m ≤ 2^94) :
    Good p base places := by
  have h (a) (ha : a ∈ p.terms) := hp.degree a ha (hr.2 a ha)
  exact ⟨hr,(Nat.mul_le_mul_left 2 (hp.size.trans hm)).trans_lt (by decide),
    fun a ha b hb => unique (h a ha) (h b hb)⟩

theorem test (hp : Hom p 4 (2^94)) (hr : reduced p)
    (hs : signs 95 165 (packed p) = true) : p.nonneg = true := by
  exact (good hp hr le_rfl).nonneg (k := 95)
    (fun a ha => bound (hp.degree a ha (hr.2 a ha))) hs

