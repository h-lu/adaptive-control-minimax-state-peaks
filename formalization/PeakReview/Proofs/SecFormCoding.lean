module

public import PeakReview.Proofs.SecCoding

/-! Preserve scan order and all rows of coefficients, including the two cross terms. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

variable (z : SecKey) (root : SectionRoot) (alt : Bool) (s : Simplex 5)

def variantsZ (i : Fin 2) : List BundleZ :=
  let X := fun j => atEnds s (root.xx j)
  let Y := atEnds s (root.yy i)
  let f := fun a b => evalPolar z alt s (X a) Y (X b).x
  [f 0 0,f 1 1,(f 0 1).plus (f 1 0)]

def headersZ : List (ℤ × ℤ) :=
  [(scaleZ root.lower.1 (byCoord s 0),root.lower.2),(byCoord s 4,2)]

def rowZ (p : BundleZ) (j q d : ℤ) : List ℤ :=
  let sub := fun a : LineZ => scaleZ d a.base+q*(a.dq+scaleZ j a.ds)
  (sub p.aim + q * scaleZ |j| p.dr) ::
  (scaleZ d p.transfer+scaleZ j (q*p.step)) :: p.extra.map sub

theorem code_variants (i : Fin 2) :
    (variants z root alt s i).map codeBundle = variantsZ z root alt s i := by
  have he (a : Response) : packed (atVertexForms s a).x = (atEnds s a).x :=
    congrArg DataZ.x (code_ends s a)
  simp only [variants,variantsZ,List.map_cons,List.map_nil,code_add,code_polar,code_ends,he]

theorem code_row (p : Polarized) (j d : ℤ) (q : Poly5) :
    (row p j q d).map packed = rowZ (codeBundle p) j (packed q) d := by
  simp only [row,rowZ,substitute,codeBundle,codeLine,List.map_cons,List.map_map,Function.comp_def,
    scaleZ,packed,value_add,value_mul,value_byInt]

theorem code_headers (p : Polarized) (j : ℤ) :
    ((headers root s).map fun t => row p j t.1 t.2).map (List.map packed) =
      (headersZ root s).map fun t => rowZ (codeBundle p) j t.1 t.2 := by
  simp only [headers,headersZ,List.map_cons,List.map_nil,code_row,scaleZ,byCoord,packed,
    value_byInt,value_input]

theorem formsZ_eq :
    evalForms z root alt s =
      (List.finRange 2).flatMap fun i =>
        (variantsZ z root alt s i).flatMap fun p =>
          z.projections.flatMap fun j =>
            (headersZ root s).map fun t => rowZ p j t.1 t.2 := by rfl

theorem code_forms :
    (sectionForms z root alt s).map (List.map packed) = evalForms z root alt s := by
  rw [forms_eq,formsZ_eq]
  simp only [List.map_flatMap,code_headers,← code_variants,List.flatMap_map]

