module

public import PeakReview.Proofs.BackBounds

/-! Packaging integer enclosures as ordered subcells of the two dimensions. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

theorem induced {u c : Cell n} {x : Vec n} (hx : inCell N c x) (hs : ∀ i, sub (u i) (c i)) :
    subcell u c := fun i => ⟨(hs i).1,bounds (hx i),(hs i).2⟩

def cell9 (P Q T : Ray) (X Y Z : ZI) : Cell 9 := ![P.x,P.y,Q.x,Q.y,T.x,T.y,X,Y,Z]
def cell6 (P Q : Ray) (X Y : ZI) : Cell 6 := ![P.x,P.y,Q.x,Q.y,X,Y]

theorem in9 (hz : rayIn N P H.z) (hv : rayIn N Q H.v) (hx : rayIn N T H.x)
    (ha : magIn N X H.a) (hb : magIn N Y H.b) (hq : holdsI N Z H.q) :
    inCell N (cell9 P Q T X Y Z) (termCoords H) := by
  intro i
  fin_cases i
  · exact hz.2.1.2
  · exact hz.2.2.2
  · exact hv.2.1.2
  · exact hv.2.2.2
  · exact hx.2.1.2
  · exact hx.2.2.2
  · exact ha.2
  · exact hb.2
  exact hq

theorem sub9 {P' Q' T' : Ray} {X' Y' Z' : ZI}
    (sz : raySub P P') (sv : raySub Q Q') (sx : raySub T T')
    (sa : sub X X') (sb : sub Y Y') (sq : sub Z Z') (i : Fin 9) :
    sub (cell9 P Q T X Y Z i) (cell9 P' Q' T' X' Y' Z' i) := by
  fin_cases i
  · exact sz.1
  · exact sz.2.1
  · exact sv.1
  · exact sv.2.1
  · exact sx.1
  · exact sx.2.1
  · exact sa
  · exact sb
  exact sq

theorem in6 {p : Mix} (hz : rayIn N P p.z) (hv : rayIn N Q p.v)
    (ha : magIn N X p.a) (hb : magIn N Y p.b) :
    inCell N (cell6 P Q X Y) (mixCoords p) := by
  intro i
  fin_cases i
  · exact hz.2.1.2
  · exact hz.2.2.2
  · exact hv.2.1.2
  · exact hv.2.2.2
  · exact ha.2
  exact hb.2

theorem sub6 {P' Q' : Ray} {X' Y' : ZI}
    (sz : raySub P P') (sv : raySub Q Q') (sa : sub X X') (sb : sub Y Y') (i : Fin 6) :
    sub (cell6 P Q X Y i) (cell6 P' Q' X' Y' i) := by
  fin_cases i
  · exact sz.1
  · exact sz.2.1
  · exact sv.1
  · exact sv.2.1
  · exact sa
  exact sb

theorem raySub.trans (h : raySub P Q) (h' : raySub Q T) : raySub P T :=
  ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h'.2.2.trans h.2.2⟩

theorem raySub.refl (P) : raySub P P := ⟨sub.refl _,sub.refl _,rfl⟩

