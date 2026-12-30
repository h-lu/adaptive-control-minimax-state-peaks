module

public import PeakReview.Proofs.ProjectionBlend
public import PeakReview.Proofs.VertexSpan

/-! Real polarized form with distinct copies of the first response variable. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

variable {z : SecKey} {w : SectionData} {i j : Fin 2} {g p q x y : ℝ}

variable {m : Multiplier} {s : Simplex 5} {root : SectionRoot} {v : Vec 5}
  {a b : Polarized} {t r : ℝ} {d ss : ℤ} {Q : Poly5}

structure Value where
  x : ℝ
  noise : ℝ
  mu : ℝ
  loss : ℝ

def eval (v : Vec 5) (a : EndpointPoly) : Value :=
  ⟨a.x.value v,a.noise.value v,a.mu.value v,a.loss.value v⟩

def read (w : SectionData) (r : Response) : Value :=
  ⟨onForm r.v w.base,onForm r.noise w.base,onForm r.mu w.base,onForm r.loss w.base⟩

def actual (z : SecKey) (w : SectionData) (i : Fin 2) : Value :=
  let a := z.atResponse w i (w.response i)
  ⟨w.response i,a 0,a 1,a 2⟩

def mix (t : ℝ) (X Y : Value) : Value :=
  ⟨interp t X.x Y.x,interp t X.noise Y.noise,interp t X.mu Y.mu,interp t X.loss Y.loss⟩

theorem interpolate_row {rr : Fin 2 → Response} (h : responseOn z w i rr) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, mix t (read w (rr 0)) (read w (rr 1)) = actual z w i := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨t,ht,he⟩ := segment h₁ h₂
  have hh := h₃ _ ht
  dsimp only at he hh
  rw [he] at hh
  refine ⟨t,ht,?_⟩
  dsimp only [mix,read,actual]
  rw [hh,he]
  rfl

theorem read_linear (hv : ∀ i, w.base i = ∑ j, v j*(s j i:ℝ)) (f : LF) :
    (linearSP s f).value v = onForm f w.base := by
  have hw : w.base = ∑ j, v j • Poly.realVec (s j) := by
    ext i
    rw [Finset.sum_apply]
    exact hv i
  rw [Sparse.linear,←Poly.at_form,hw,map_sum]
  simp only [map_smul,smul_eq_mul,Poly.at_vertex]

theorem read_endpoint (hv : ∀ i, w.base i = ∑ j, v j*(s j i:ℝ)) (r : Response) :
    eval v (atVertexForms s r) = read w r := by
  simp only [eval,atVertexForms,read,read_linear hv]

def leftTerm (z : SecKey) (w : SectionData) (y : ℝ) :=
  (z.e:ℝ)*z.τ*(w.k*w.p*w.s-z.σ*z.ε*w.v*y)

def rightTerm (z : SecKey) (w : SectionData) (x : ℝ) :=
  (z.τ:ℝ)*(w.p*w.s-z.σ*w.v*x)

def factor (z : SecKey) (w : SectionData) := if z.row = 0 then w.k*w.a z else w.u

def chosen (z : SecKey) (X Y : Value) := if z.row = 0 then X else Y

def charges (z : SecKey) (w : SectionData) (X Y : Value) (x : ℝ) :=
  (w.k*w.a z*X.noise+w.u*Y.noise)*x + X.mu*leftTerm z w Y.x + Y.mu*rightTerm z w x

def credit (z : SecKey) (w : SectionData) (alt : Bool) (X Y : Value) (x : ℝ) :=
  let loss := (chosen z X Y).loss
  let dx := if alt then loss else 0
  let dy := if alt then 0 else loss
  let multiplier := if z.row = 0 then leftTerm z w Y.x else rightTerm z w x
  2*factor z w*(w.v-dx)*x + 2*(w.u-dy)*multiplier

def objective (z : SecKey) (w : SectionData) (alt : Bool) (X Y : Value) (x : ℝ) :=
  (z.ν:ℝ)*(4*w.k*w.p + 2*w.p*(2*w.k-w.k*w.a z-w.u)*w.q - charges z w X Y x)
    + credit z w alt X Y x + 2*(2*(z.ν:ℝ)-1)*factor z w*w.p*|w.s|

def equality (z : SecKey) (w : SectionData) (y x : ℝ) :=
  2*w.p*((z.e:ℝ)*w.k*w.a z*x-z.ε*w.u*y-w.k*w.p*w.s)

def low (z : SecKey) (w : SectionData) (W : Value) (x : ℝ) :=
  4*w.p*w.u - (w.u*W.noise*x+W.mu*rightTerm z w x)

def extra (z : SecKey) (w : SectionData) (X Y : Value) (x : ℝ) : List ℝ :=
  if z.family = .large then
    let J := 2*w.p-w.q*(x+Y.x-2*w.p)
    [2+2*w.p-x-Y.x,J,w.k*w.p*J]
  else if z.family = .wide ∧ z.special = false then
    let l := low z w (chosen z X Y) x
    [w.p*l+8*w.p*w.u-4*w.u*w.q,l+8*w.p*w.u]
  else []

def expression (z : SecKey) (w : SectionData) (m : Multiplier) (X Y : Value) (x : ℝ) :=
  cost m (objective z w m.alternate X Y x) (equality z w Y.x x) (side m (extra z w X Y x) id)

