module

public import PeakReview.PlanarProof.SectionScan

/-! The five-entry sum, the integer encoding, the two branches and all
leaf conditions give exactly the specified checks. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Scan
open Sparse.Pack Sparse.Pack.Section PlanarProof.Lattice

theorem sum_eq (f : Row) : sumTest f =
    decide (((List.finRange 5).map fun j => (f j).natAbs).sum ≤ 256) := by
  apply Bool.eq_iff_iff.mpr
  rw [sumTest,Nat.ble_eq,decide_eq_true_eq]
  change (f 0).natAbs+(f 1).natAbs+(f 2).natAbs+(f 3).natAbs+(f 4).natAbs ≤ 256 ↔ _
  simp only [show List.finRange 5 = [0,1,2,3,4] by decide,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

theorem linear_eq : linearTest = linearOk := by
  funext s t
  simp only [linearTest,linearOk,sum_eq,dot_eq]

theorem small_eq : sizeTest = small := by
  funext r s
  simp only [sizeTest,small,inputOk,endsTest,endpointOk,linear_eq,sum_eq]

theorem value_eq (f : Row) : value f = linear base places f := by
  rw [linear,← List.ofFn_eq_map,← entries_eq]
  have hw (n : ℕ) : (base:ℤ)^n = ((Nat.shiftLeft 1 (96*n):ℕ):ℤ) := by
    change (base:ℤ)^n = (((1:ℕ) <<< (96*n):ℕ):ℤ)
    rw [← Int.natCast_pow,Nat.shiftLeft_eq,one_mul,pow_mul]
  simp only [entries,List.sum_cons,List.sum_nil,add_zero,add_assoc,value,hw]
  change f 0 + _ = (1:ℤ)*f 0 + _
  rw [one_mul]
  rfl

theorem end_eq : ends = atEnds := by
  funext s t
  simp only [ends,atEnds,form,byLinear,value_eq,dot_eq]

theorem lines_eq : lines = evalForms := by
  funext z r a s
  simp only [lines,evalForms,end_eq]

theorem terminal_eq : terminal = leaf := by
  funext z r s m
  simp only [terminal,leaf,small_eq,lines_eq]

theorem inspect_eq (rule : EdgeRule) (z : SecKey) (r : SectionRoot) (d : ℕ) (s : Simplex 5) (w : SectionWitness) :
    inspect rule z r d s w = check rule z r d s w := by
  induction w generalizing d s with
  | leaf m => rw [inspect,check,terminal_eq]
  | split l t ih ig =>
    cases d
    · rfl
    rw [inspect,check]
    cases rule z r s with
    | none => rfl
    | some q => simp only [ih,ig]

theorem scan_eq (rule : EdgeRule) (z : SecKey) (rs : List SectionRoot) (ws : List SectionWitness) :
    scan rule z rs ws = verify rule z rs ws := by
  induction rs generalizing ws with
  | nil => cases ws <;> rfl
  | cons r rs ih =>
    cases ws with
    | nil => rfl
    | cons w ws => rw [scan,verify,inspect_eq,ih]

end StatePeaks.Proof.PlanarProof.Scan
