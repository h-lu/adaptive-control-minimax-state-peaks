module

public import PeakReview.Proofs.RootTest
public import Mathlib.Computability.RE

/-! A total search for an exact algebraic specification of the normalized finite limit. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Logic

open Attainable Attainable.QE

def seek (n : ℕ) (k : RootCode) : Prop :=
  n < 2 ∨ ∃ c, Tendsto (val n (horizon n)) atTop (𝓝 c) ∧ specifies k c

def query (n : ℕ) (k : RootCode) : DNF :=
  if n < 2 then [[]] else exD (andD (limitD n (horizon n)) (specifiesD k))

theorem pr_query : Primrec (fun t : ℕ × RootCode => query t.1 t.2) := by
  unfold query
  apply Primrec.ite
  · fun_prop
  · exact Primrec.const _
  apply pr_exD.comp
  apply pr_both
  · unfold horizon
    fun_prop
  exact pr_specifies.comp Primrec.snd

theorem pr_seek : PrimrecPred (fun p : ℕ × RootCode => seek p.1 p.2) := by
  apply decide_real _ pr_query
  rintro ⟨n,k⟩
  change Sat [] (query n k) ↔ seek n k
  unfold query seek
  split
  · rename_i h
    simp [h]
  · rename_i h
    have hn : 1 ≤ n := by omega
    simp only [h,false_or,sat_ex,sat_and,sat_limit hn,sat_specifies]

open Encodable

def extractCode (j : ℕ) : RootCode := (decode j).getD ([],0,0,0)

theorem pr_extract : Primrec extractCode :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

theorem search_total (n : ℕ) : ∃ j, seek n (extractCode j) := by
  by_cases h : n < 2
  · exact ⟨0,.inl h⟩
  obtain ⟨k,c,hc,hk⟩ := value_code (n := n) (by omega) (horizon n)
  refine ⟨encode k,.inr ⟨c,hc,?_⟩⟩
  rw [extractCode,encodek]
  exact hk

theorem compute_code :
    ∃ compute : ℕ → RootCode, Computable compute ∧ ∀ n, seek n (compute n) := by
  have h : ComputablePred (fun p : ℕ × ℕ => seek p.1 (extractCode p.2)) :=
    (pr_seek.comp (Primrec.fst.pair (pr_extract.comp Primrec.snd))).computablePred
  have hc := Computable.find (P := fun n j => seek n (extractCode j)) h search_total
  exact ⟨_,pr_extract.to_comp.comp hc,fun n => Nat.find_spec (search_total n)⟩

theorem finiteLeading : Claim.finiteLeading := by
  obtain ⟨compute,hc,h⟩ := compute_code
  refine ⟨compute,hc,?_⟩
  intro n hn
  obtain ⟨c,hv,hs⟩ := (h n).resolve_left (not_lt.mpr hn)
  exact ⟨c,hv,algebraic_limit (by omega) _ hv,hs⟩

