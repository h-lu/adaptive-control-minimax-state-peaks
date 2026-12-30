module

public import PeakReview.Proofs.SecNumbers

/-! Kronecker evaluation commutes with polarization, including the two distinct sets of auxiliary inequalities. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

def codeLine (a : LinearQ) : LineZ := ⟨packed a.base,packed a.dq,packed a.ds⟩
def codeBundle (p : Polarized) : BundleZ :=
  ⟨codeLine p.aim,packed p.dr,packed p.transfer,packed p.step,p.extra.map codeLine⟩
def codeEnd (a : EndpointPoly) : DataZ :=
  ⟨packed a.x,packed a.noise,packed a.mu,packed a.loss⟩

theorem code_ends (s : Simplex 5) (a : Response) :
    codeEnd (atVertexForms s a) = atEnds s a := by
  simp only [codeEnd,atVertexForms,atEnds,byLinear,packed,value_linear]

theorem code_plus (a b : LinearQ) :
    codeLine (a.plus b) = (codeLine a).plus (codeLine b) := by
  simp only [codeLine,LineZ.plus,LinearQ.plus,packed,value_add]

theorem code_zip (l r : List LinearQ) :
    (List.zipWith LinearQ.plus l r).map codeLine =
      List.zipWith LineZ.plus (l.map codeLine) (r.map codeLine) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    cases r with
    | nil => rfl
    | cons b r => simp only [List.zipWith_cons_cons,List.map_cons,code_plus,ih]

theorem code_add (a b : Polarized) :
    codeBundle (a.plus b) = (codeBundle a).plus (codeBundle b) := by
  simp only [codeBundle,BundleZ.plus,Polarized.plus,code_plus,code_zip,packed,value_add]

set_option maxHeartbeats 1200000 in
theorem code_polar (z : SecKey) (alt : Bool) (s : Simplex 5) (f y : EndpointPoly) (x : Poly5) :
    codeBundle (polarize z alt s f y x) = evalPolar z alt s (codeEnd f) (codeEnd y) (packed x) := by
  simp only [codeBundle,polarize,evalPolar,codeEnd,codeLine,packed,scaleZ,byCoord,
    apply_ite Prod.fst,apply_ite Prod.snd,apply_ite EndpointPoly.noise,apply_ite EndpointPoly.mu,
    apply_ite DataZ.noise,apply_ite DataZ.mu,
    apply_ite (List.map codeLine),List.map_cons,List.map_nil,value_ite,
    value_mul,value_input,value_add,value_sub,value_byInt,value_neg,
    value_num 0,value_num 2,value_num 4,value_num 8,Nat.cast_zero,Nat.cast_ofNat]

