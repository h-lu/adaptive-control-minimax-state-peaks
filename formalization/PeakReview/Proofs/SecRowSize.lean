module

public import PeakReview.Proofs.SecPolarSize

/-! Quartic degree and coefficient bound for every row after both substitutions, with all endpoint and auxiliary choices. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

variable {s : Simplex 5} {z : SecKey} {root : SectionRoot} {p : Polarized}
  {q : Poly5} {d j : ℤ} {alt : Bool}

def ok (f : Poly5) : Prop := Hom f 4 (2^48) ∧ reduced f

def substitute (j : ℤ) (q : Poly5) (d : ℤ) (a : LinearQ) :=
  SP.byInt d a.base+q*(a.dq+SP.byInt j a.ds)

def row (p : Polarized) (j : ℤ) (q : Poly5) (d : ℤ) : List Poly5 :=
  (substitute j q d p.aim + q * SP.byInt |j| p.dr) ::
  (SP.byInt d p.transfer+SP.byInt j (q*p.step)) :: p.extra.map (substitute j q d)

theorem sub_size {a : LinearQ} (ha : Aff a 128) (hj : j.natAbs ≤ 1)
    (hq : Hom q 1 (8*256)) (hd : d.natAbs ≤ 8) :
    Hom (substitute j q d a) 4 (2^46) :=
  ((times_le hd ha.main).add (hq.mul (ha.dq.add (ha.ds.unit hj)))).mono (by decide)

theorem row_size (hp : Bundle p 128) (hj : j.natAbs ≤ 1) (hq : Hom q 1 (8*256))
    (hd : d.natAbs ≤ 8) (f : Poly5) (hf : f ∈ row p j q d) : ok f := by
  simp only [row,List.mem_cons,List.mem_map] at hf
  rcases hf with rfl|rfl|⟨a,ha,rfl⟩
  · refine ⟨((sub_size hp.aim hj hq hd).add (hq.mul (hp.dr.unit ?_))).mono
      (by decide),reduced_add ..⟩
    rcases abs_choice j with e|e <;> rw [e] <;> simpa using hj
  · exact ⟨((times_le hd hp.transfer).add ((hq.mul hp.step).unit hj)).mono
      (by decide),reduced_add ..⟩
  exact ⟨(sub_size (hp.extra _ ha) hj hq hd).mono (by decide),reduced_add ..⟩

theorem allowed (hj : j ∈ z.projections) : j.natAbs ≤ 1 := by
  unfold SecKey.projections at hj
  split at hj
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> decide
  split at hj
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> decide
  split at hj
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · decide
    exact unit_e z
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl <;> decide

def variants (z : SecKey) (root : SectionRoot) (alt : Bool) (s : Simplex 5)
    (i : Fin 2) : List Polarized :=
  let X := fun j => atVertexForms s (root.xx j)
  let Y := atVertexForms s (root.yy i)
  let f := fun a b => polarize z alt s (X a) Y (X b).x
  [f 0 0,f 1 1,(f 0 1).plus (f 1 0)]

def headers (root : SectionRoot) (s : Simplex 5) : List (Poly5 × ℤ) :=
  [(SP.byInt root.lower.1 (inputs s 0),root.lower.2),(inputs s 4,2)]

theorem forms_eq (z : SecKey) (root : SectionRoot) (alt : Bool) (s : Simplex 5) :
    sectionForms z root alt s =
    (List.finRange 2).flatMap fun i =>
      (variants z root alt s i).flatMap fun p =>
        z.projections.flatMap fun j =>
          (headers root s).map fun t => row p j t.1 t.2 := by rfl

theorem variant_size (h : small root s = true) (i : Fin 2)
    (hp : p ∈ variants z root alt s i) : Bundle p 128 := by
  simp only [small,Bool.and_eq_true] at h
  have hx (j : Fin 2) := ends_ok
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2 j (List.mem_finRange j))).1
  have hy := ends_ok
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2 i (List.mem_finRange i))).2
  have hb (a b : Fin 2) := polar_size z alt h.1.1 (hx a) hy (hx b).v
  simp only [variants,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact (hb 0 0).double
  · exact (hb 1 1).double
  exact (hb 0 1).plus (hb 1 0)

theorem header_size (h : small root s = true) (ht : (q,d) ∈ headers root s) :
    Hom q 1 (8*256) ∧ d.natAbs ≤ 8 := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [headers,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at ht
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨times_le h.1.2.1 (inputs_ok h.1.1 0),h.1.2.2⟩
  exact ⟨(inputs_ok h.1.1 4).mono (by decide),by decide⟩

theorem row_ok (h : small root s = true) {xs : List Poly5}
    (hx : xs ∈ sectionForms z root alt s) : ∀ f ∈ xs, ok f := by
  rw [forms_eq] at hx
  simp only [List.mem_flatMap,List.mem_map] at hx
  obtain ⟨i,_,p,hp,j,hj,⟨q,d⟩,hd,rfl⟩ := hx
  obtain ⟨hq,hd⟩ := header_size h hd
  exact row_size (variant_size h i hp) (allowed hj) hq hd

