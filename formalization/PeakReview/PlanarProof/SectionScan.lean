module

public import PeakReview.PlanarProof.SectionLatticeProof

/-! Direct five-coordinate tests. Endpoints, multipliers and sign masks
are still evaluated for every row of every terminal simplex. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Scan
open Sparse.Pack Sparse.Pack.Section PlanarProof.Lattice

def sumTest (f : Row) := Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add
    (f 0).natAbs (f 1).natAbs) (f 2).natAbs) (f 3).natAbs) (f 4).natAbs) 256

def linearTest (s : Simplex 5) (t : LF) := sumTest (fun j => dot t (s j))

def endsTest (s : Simplex 5) (x : Response) :=
  linearTest s x.v && linearTest s x.noise && linearTest s x.mu && linearTest s x.loss

def sizeTest (root : SectionRoot) (s : Simplex 5) :=
  (List.finRange 5).all (fun i => sumTest fun j => s j i) &&
    decide (root.lower.1.natAbs ≤ 8 ∧ root.lower.2.natAbs ≤ 8) &&
    (List.finRange 2).all fun j => endsTest s (root.xx j) && endsTest s (root.yy j)

def value (f : Row) :=
  f 0 + ((Nat.shiftLeft 1 96:ℕ):ℤ) * f 1 + ((Nat.shiftLeft 1 2304:ℕ):ℤ)*f 2 + ((Nat.shiftLeft 1 3552:ℕ):ℤ)*f 3 + ((Nat.shiftLeft 1 3936:ℕ):ℤ)*f 4

def form (s : Simplex 5) (t : LF) := value (fun j => dot t (s j))

def ends (s : Simplex 5) (x : Response) : DataZ :=
  ⟨form s x.v,form s x.noise,form s x.mu,form s x.loss⟩

def lines (z : SecKey) (root : SectionRoot) (alt : Bool) (s : Simplex 5) :
    List (List ℤ) :=
  let X := fun i => ends s (root.xx i)
  let headers := [(scaleZ root.lower.1 (byCoord s 0),root.lower.2),(byCoord s 4,(2 : ℤ))]
  (List.finRange 2).flatMap fun j =>
    let y := ends s (root.yy j)
    let f := fun a b => evalPolar z alt s (X a) y (X b).x
    [f 0 0,f 1 1,(f 0 1).plus (f 1 0)].flatMap fun p =>
      z.projections.flatMap fun ss =>
        headers.map fun (q,d) =>
          let sub := fun a : LineZ => scaleZ d a.base+q*(a.dq+scaleZ ss a.ds)
          (sub p.aim + q * scaleZ |ss| p.dr) ::
          (scaleZ d p.transfer+scaleZ ss (q*p.step)) :: p.extra.map sub

def terminal (z : SecKey) (root : SectionRoot) (s : Simplex 5) (m : Multiplier) :=
  let data := lines z root m.alternate s
  sizeTest root s && tiny m &&
    ((!m.alternate || z.allowAlt) && decide (0 < m.dDen ∧ 0 < m.zDen ∧ 0 ≤ m.zNum ∧
      m.column ≠ 1 ∧ (m.column = 0 → m.zNum = 0)) && !data.isEmpty &&
      data.all (rowTest m))

def inspect (rule : EdgeRule) (z : SecKey) (root : SectionRoot) : ℕ → Simplex 5 → SectionWitness → Bool
  | _, s, .leaf m => terminal z root s m
  | 0, _, .split _ _ => false
  | depth+1, s, .split l r =>
    match rule z root s with
    | none => false
    | some (i,j) =>
      let (a,b) := splitEdge s i j
      i != j && inspect rule z root depth a l && inspect rule z root depth b r

def scan (rule : EdgeRule) (z : SecKey) : List SectionRoot → List SectionWitness → Bool
  | [], [] => true
  | root::rs, w::ws => inspect rule z root 8 root.vertices w && scan rule z rs ws
  | _, _ => false

end StatePeaks.Proof.PlanarProof.Scan
