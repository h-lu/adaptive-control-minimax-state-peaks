module

public import PeakReview.Proofs.SecDigit
public import PeakReview.Proofs.SecWitness

/-! Recover the exact support union and the order scanned by the frozen first-conflict rule. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

variable {f g : Poly5}

def cmp (a b : Expn 5) := !(List.ofFn b).reverse.lex (List.ofFn a).reverse

theorem cmp_iff (a b : Expn 5) :
    cmp a b = true ↔ (List.ofFn a).reverse ≤ (List.ofFn b).reverse := by
  have h (x y : List ℕ) : (!y.lex x) = true ↔ x ≤ y := by simp
  exact h _ _

theorem cmp_antisymm (a b : Expn 5) (h : cmp a b = true) (h' : cmp b a = true) :
    a = b := List.ofFn_injective (List.reverse_injective
      (le_antisymm ((cmp_iff ..).mp h) ((cmp_iff ..).mp h')))

theorem sorted (l : List (Expn 5)) :
    (l.mergeSort cmp).Pairwise (fun a b => cmp a b = true) := by
  apply List.pairwise_mergeSort
  · intro a b c hab hbc
    exact (cmp_iff ..).mpr (((cmp_iff ..).mp hab).trans ((cmp_iff ..).mp hbc))
  · intro a b
    simp only [Bool.or_eq_true,cmp_iff]
    exact le_total ..

set_option maxRecDepth 8192 in
theorem ordered : powers.Pairwise (fun a b => cmp a b = true) := by decide +kernel

def combined (f g : Poly5) := uniqueBy samePower ((f.terms ++ g.terms).map Prod.fst)

def present (x y : ℤ) (e : Expn 5) := digit x e != 0 || digit y e != 0

theorem source_mem (hf : ok f) {a : Expn 5} (ha : a ∈ f.terms.map Prod.fst) :
    a ∈ powers := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact contains (hf.1.degree _ hb (hf.2.2 _ hb))

theorem support_eq (hf : ok f) (hg : ok g) :
    (combined f g).mergeSort cmp = powers.filter (present (packed f) (packed g)) := by
  obtain ⟨hn,hm⟩ := Poly.unique_spec same_power ((f.terms ++ g.terms).map Prod.fst)
  have hh := List.mergeSort_perm (combined f g) cmp
  apply List.Perm.eq_of_pairwise (fun a b _ _ => cmp_antisymm a b) (sorted ..)
    (List.Pairwise.filter _ ordered)
  apply (List.perm_ext_iff_of_nodup (hn.perm hh.symm)
    ((List.Nodup.of_map spot distinct).filter _)).mpr
  intro e
  rw [hh.mem_iff,combined,hm,List.map_append,List.mem_append,List.mem_filter]
  by_cases h : e ∈ powers
  · simp [present,h,coeff_eq hf h,coeff_eq hg h,is_present hf,is_present hg]
  simp [h,mt (source_mem hf) h,mt (source_mem hg) h]

def entriesZ (x y : ℤ) :=
  (powers.filter (present x y)).map fun e => ConflictRow.mk e (digit x e) (digit y e)

def conflicts (l : List ℤ) : List ConflictRow :=
  match l with
  | x::y::_ => entriesZ x y
  | _ => []

theorem conflicts_eq {r : List Poly5} (hr : ∀ p ∈ r, ok p) :
    conflictRows r = conflicts (r.map packed) := by
  match r with
  | [] | [_] => rfl
  | f::g::t =>
    have hf := hr f (by simp)
    have hg := hr g (by simp)
    change ((combined f g).mergeSort cmp).map _ = entriesZ _ _
    rw [support_eq hf hg,entriesZ]
    apply List.map_congr_left
    intro e he
    have h := (List.mem_filter.mp he).1
    simp only [coeff_eq hf h,coeff_eq hg h]

