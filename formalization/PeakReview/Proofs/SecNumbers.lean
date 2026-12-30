module

public import PeakReview.Proofs.SecRowSize

/-! Compute the integer evaluations using the same endpoint orientation, loss choice and ordering as sectionForms. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

def scaleZ (a x : ℤ) := a*x

def byCoord (s : Simplex 5) (i : Fin 5) :=
  linear base places (fun j => s j i)

def byLinear (s : Simplex 5) (f : LF) :=
  linear base places (fun j => hdProd f (s j))

structure LineZ where
  base : ℤ
  dq : ℤ
  ds : ℤ

/-- Objective, absolute-value coefficient, transfer terms and allowed auxiliary inequalities. -/
structure BundleZ where
  aim : LineZ
  dr : ℤ
  transfer : ℤ
  step : ℤ
  extra : List LineZ

/-- Add corresponding coefficients of two forms. -/
def LineZ.plus (u v : LineZ) : LineZ := ⟨u.base+v.base,u.dq+v.dq,u.ds+v.ds⟩
/-- Add the two mixed terms in the quadratic interpolation in x. -/
def BundleZ.plus (u v : BundleZ) : BundleZ :=
  ⟨u.aim.plus v.aim,u.dr+v.dr,u.transfer+v.transfer,u.step+v.step,
    List.zipWith LineZ.plus u.extra v.extra⟩

/-- The four endpoint descriptors evaluated at the chosen integer weights. -/
structure DataZ where
  x : ℤ
  noise : ℤ
  mu : ℤ
  loss : ℤ

/-- Substitute the current simplex into a response descriptor. -/
def atEnds (s : Simplex 5) (a : Response) : DataZ :=
  ⟨byLinear s a.v,byLinear s a.noise,byLinear s a.mu,byLinear s a.loss⟩

/-- (D.10)–(D.13). The first x argument supplies n, μ and 2K. The last
one supplies the remaining x factors. The auxiliary list is domain-specific. -/
def evalPolar (z : SecKey) (alt : Bool) (s : Simplex 5)
    (first Y : DataZ) (x : ℤ) : BundleZ :=
  let a₀ := byCoord s
  let p := a₀ 0
  let k := a₀ 1
  let u := a₀ 2
  let v := a₀ 3
  let t := a₀ 4
  let y := Y.x
  let a := scaleZ z.e (u+scaleZ z.σ v)
  let ka := if z.row = 0 then k*a else u*t
  let r := if z.row = 0 then first.loss else Y.loss
  let (dx,dy) := if alt then (r,(0 : ℤ)) else (0,r)
  let A₀ := scaleZ (-z.e*z.τ*z.σ*z.ε) (v*y*t)
  let A₁ := scaleZ (z.e*z.τ) (k*p)
  let B₀ := scaleZ (-z.τ*z.σ) (v*x*t)
  let B₁ := scaleZ z.τ (p*t)
  let (h₀,h₁) := if z.row = 0 then (A₀,A₁) else (B₀,B₁)
  let r₀ := (k*a*first.noise+u*t*Y.noise)*x+first.mu*A₀+Y.mu*B₀
  let r₁ := first.mu*A₁+Y.mu*B₁
  let d₀ := 2*ka*(v-dx)*x+2*(u-dy)*h₀
  let d₁ := 2*(u-dy)*h₁
  let c₀ := 4*k*p*t*t
  let c₁ := 2*p*(2*k*t-k*a-u*t)
  let m := scaleZ z.ν
  let transfer := 2*p*(scaleZ z.e (k*a*x)-scaleZ z.ε (u*y*t))
  let extra : List LineZ :=
    if z.family = .large then
      let gap := 2*(t+p)-x-y
      let head₀ := 2*p*t
      let head₁ := 2*p-x-y
      [⟨gap*t*t*t,0,0⟩,⟨head₀*t*t,head₁*t*t,0⟩,⟨head₀*k*p,head₁*k*p,0⟩]
    else if z.family = .wide ∧ z.special = false then
      let W := if z.row = 0 then first else Y
      let low := 4*p*u*t-(u*W.noise-scaleZ (z.τ*z.σ) (v*W.mu))*x
      let slope := scaleZ z.τ (p*W.mu)
      [⟨p*low+8*p*u*t*t,-4*u*t*t,-p*slope⟩,⟨low*t+8*p*u*t*t,0,-t*slope⟩]
    else []
  ⟨⟨m (c₀-r₀)+d₀,m c₁,d₁-m r₁⟩,scaleZ (2*(2*z.ν-1)) (ka*p),
    transfer,-2*k*p*p,extra⟩

/-- Scan order is y, the two x endpoints then the sum of the cross terms,
the permitted sign of s and finally the lower and upper q endpoints. -/
def evalForms (z : SecKey) (root : SectionRoot) (alt : Bool) (s : Simplex 5) :
    List (List ℤ) :=
  let X := fun i => atEnds s (root.xx i)
  let headers := [(scaleZ root.lower.1 (byCoord s 0),root.lower.2),(byCoord s 4,(2 : ℤ))]
  (List.finRange 2).flatMap fun j =>
    let y := atEnds s (root.yy j)
    let f := fun a b => evalPolar z alt s (X a) y (X b).x
    [f 0 0,f 1 1,(f 0 1).plus (f 1 0)].flatMap fun p =>
      z.projections.flatMap fun ss =>
        headers.map fun (q,d) =>
          let sub := fun a : LineZ => scaleZ d a.base+q*(a.dq+scaleZ ss a.ds)
          (sub p.aim + q * scaleZ |ss| p.dr) ::
          (scaleZ d p.transfer+scaleZ ss (q*p.step)) :: p.extra.map sub


