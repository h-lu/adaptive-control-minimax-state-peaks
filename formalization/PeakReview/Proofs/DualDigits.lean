module

public import PeakReview.Proofs.SignBit

/-! Nonnegativity of a vector of signed coefficients can be tested in parallel. The absolute mass bound prevents overflow and the high bit of each slot detects a negative digit. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Dual

open Sparse Sparse.Pack

def width : ℕ := 95
def radix : ℕ := 2^(width+1)

def total (p : Fin n → ℤ) := ∑ i, (p i).natAbs
def reprZ (p : Fin n → ℤ) := ∑ i, p i * (radix:ℤ)^i.val

private def entry (p : Fin n → ℤ) (i : Fin n) : TermZ 1 := ⟨fun _ => i.val,p i⟩
private def all (p : Fin n → ℤ) := List.ofFn (entry p)
private def idWeight : Expn 1 := fun _ => 1

private theorem at_index (p : Fin n → ℤ) (i : Fin n) :
    index idWeight (entry p i).1 = i.val := by
  simp [index,idWeight,entry]

private theorem encode (p : Fin n → ℤ) :
    code radix idWeight (all p) = reprZ p := by
  simp only [Pack.code,all,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    unitTerm,at_index];rfl

private theorem overall (p : Fin n → ℤ) : mass (all p) = total p := by
  simp only [mass,all,List.map_ofFn,List.sum_ofFn];rfl

private theorem indices (p : Fin n → ℤ) :
    ((all p).map (fun a => index idWeight a.1)).Nodup := by
  unfold all
  rw [List.map_ofFn,List.nodup_ofFn]
  intro i j he
  simp only [Function.comp_apply,at_index] at he
  exact Fin.ext he

theorem select (p : Fin n → ℤ) (i : Fin n) (hm : 2*total p < radix) :
    ∃ u v, reprZ p = u + (radix:ℤ)^i.val * (p i+(radix:ℤ)*v) ∧
      2*u.natAbs < radix^i.val ∧ 2*(p i).natAbs < radix := by
  have ha : entry p i ∈ all p := List.mem_ofFn.mpr ⟨i,rfl⟩
  let l := (all p).erase (entry p i)
  have ht : (all p).Perm (entry p i :: l) := List.perm_cons_erase ha
  have hn : i.val ∉ l.map (fun a => index idWeight a.1) := by
    have hs := ((ht.map (fun a => index idWeight a.1)).nodup_iff.mp (indices p))
    rw [List.map_cons,at_index] at hs
    exact (List.nodup_cons.mp hs).1
  have hs (a : TermZ 1) (ha : a ∈ l) : index idWeight a.1 ≠ i.val :=
    fun he => hn <| List.mem_map.mpr ⟨a,ha,he⟩
  have hr : 0 < radix := by omega
  obtain ⟨u,v,he,hu⟩ := separated hr hs
  have hx : total p = mass (entry p i :: l) := by rw [← overall];exact (ht.map _).sum_eq
  rw [mass_cons] at hx
  change total p = (p i).natAbs + mass l at hx
  refine ⟨u,v,?_,small_lower (by omega) hu,by omega⟩
  have h₁ : code radix idWeight (all p) = code radix idWeight (entry p i :: l) :=
    (ht.map _).sum_eq
  rw [← encode,h₁,code_cons,at_index,he,pow_succ]
  change p i * _ + _ = _
  ring

def flagsOK (n z : ℕ) : Bool := Nat.beq (Nat.land z (flags width n)) 0

theorem each_nonneg {p : Fin n → ℤ} (hm : 2*total p < radix)
    (hp : 0 ≤ reprZ p) (ht : flagsOK n (reprZ p).toNat) (i : Fin n) : 0 ≤ p i := by
  by_contra! hi
  obtain ⟨u,v,he,hu,hc⟩ := select p i hm
  have hh := negative_digit hi hc hu he hp
  have h₁ : (reprZ p).toNat.testBit (width+(width+1)*i.val) := by
    apply high_bit
    rw [show (2:ℕ)^width = radix/2 by unfold radix; rw [pow_succ,Nat.mul_div_cancel _ (by decide)]]
    exact hh
  have h₂ := high_bit (k := width) (i := i.val) (flags_digit width _ _ i.isLt).ge
  have h₃ : (reprZ p).toNat &&& flags width n = 0 := Nat.beq_eq.mp ht
  have h₄ := congrArg (fun v : ℕ => v.testBit (width+(width+1)*i.val)) h₃
  simp only [Nat.testBit_and,h₁,h₂,Nat.zero_testBit] at h₄
  contradiction

