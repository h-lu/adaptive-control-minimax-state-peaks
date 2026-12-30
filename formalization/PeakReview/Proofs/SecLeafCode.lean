module

public import PeakReview.Proofs.SecFormCoding

/-! One common rational pair, exact denominator clearing, and a kernel sign test for all row coefficients. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

variable {z : SecKey} {root : SectionRoot} {s : Simplex 5} {m : Multiplier}

def tiny (m : Multiplier) : Bool :=
  decide (m.dDen.natAbs ≤ 2^20 ∧ m.zDen.natAbs ≤ 2^20 ∧
    m.dNum.natAbs ≤ 2^20 ∧ m.zNum.natAbs ≤ 2^20)

def clearTest (m : Multiplier) (f g v : ℤ) :=
  signs 95 165 ((m.dDen*m.zDen)*f+(m.dNum*m.zDen)*g+(m.zNum*m.dDen)*v)

def rowTest (m : Multiplier) (r : List ℤ) : Bool :=
  match r with
  | f::g::hs =>
    let h := if m.column = 0 then some 0 else hs[m.column-2]?
    match h with
    | none => false
    | some v => clearTest m f g v
  | _ => false

def leaf (z : SecKey) (root : SectionRoot) (s : Simplex 5) (m : Multiplier) :=
  let data := evalForms z root m.alternate s
  small root s && tiny m &&
    ((!m.alternate || z.allowAlt) && decide (0 < m.dDen ∧ 0 < m.zDen ∧ 0 ≤ m.zNum ∧
      m.column ≠ 1 ∧ (m.column = 0 → m.zNum = 0)) && !data.isEmpty &&
      data.all (rowTest m))

theorem clear_ok {f g v : Poly5} (ht : tiny m = true)
    (hf : Hom f 4 (2^48)) (hg : Hom g 4 (2^48)) (hv : Hom v 4 (2^48))
    (h : clearTest m (packed f) (packed g) (packed v) = true) :
    (SP.byInt (m.dDen*m.zDen) f + SP.byInt (m.dNum*m.zDen) g +
      SP.byInt (m.zNum*m.dDen) v).nonneg = true := by
  unfold tiny at ht
  obtain ⟨hd,hz,hn,hm⟩ := of_decide_eq_true ht
  have bound {a b : ℤ} (ha : a.natAbs ≤ 2^20) (hb : b.natAbs ≤ 2^20) :
      (a*b).natAbs ≤ 2^40 := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul ha hb).trans (by decide)
  apply test (((times_le (bound hd hz) hf).add (times_le (bound hn hz) hg)).add
    (times_le (bound hm hd) hv) |>.mono (by decide)) (reduced_add ..)
  simp only [packed,value_add,value_byInt]
  exact h

theorem row_test {r : List Poly5} (ht : tiny m = true) (hr : ∀ f ∈ r, ok f)
    (h : rowTest m (r.map packed) = true) : positiveCombination m r = true := by
  have h₄ : r.all SP.fourth = true := List.all_eq_true.mpr fun f hf =>
    (hr _ hf).1.fourth (hr _ hf).2
  match r with
  | [] | [_] => contradiction
  | f::g::hs =>
    have hf := (hr f (by simp)).1
    have hg := (hr g (by simp)).1
    have hx : (if m.column = 0 then some 0 else (hs.map packed)[m.column-2]?) =
        (if m.column = 0 then some (0 : Poly5) else hs[m.column-2]?).map packed := by
      split
      · simp only [Option.map_some,packed,value_num 0,Nat.cast_zero]
      exact List.getElem?_map
    simp only [List.map_cons,rowTest,hx] at h
    rw [positiveCombination]
    cases he : (if m.column = 0 then some (0 : Poly5) else hs[m.column-2]?) with
    | none => rw [he] at h; contradiction
    | some v =>
      rw [he] at h
      have hv : Hom v 4 (2^48) := by
        split at he
        · injection he with he
          rw [← he]; exact Hom.zero ..
        exact (hr v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_of_getElem? he)))).1
      exact Bool.and_eq_true_iff.mpr ⟨h₄,clear_ok ht hf hg hv h⟩

theorem leaf_ok (hl : leaf z root s m = true) : sectionLeaf z root s m = true := by
  simp only [leaf,← code_forms,List.isEmpty_map,Bool.and_eq_true] at hl
  obtain ⟨⟨hs,ht⟩,⟨⟨ha,hd⟩,hn⟩,hr⟩ := hl
  simp only [sectionLeaf,Bool.and_eq_true,ha,hd,hn]
  refine ⟨⟨⟨trivial,trivial⟩,trivial⟩,List.all_eq_true.mpr ?_⟩
  intro xs hx
  exact row_test ht (row_ok hs hx) (List.all_eq_true.mp hr _ (List.mem_map_of_mem hx))

