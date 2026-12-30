module

public import PeakReview.Proofs.LaneNarrow

/-! Rounded determinant products, tightened determinants and central slab upper bounds on the terminal scale. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp

variable {x y z a b k j : ℕ} {f g h : ℕ → ℕ}

open scoped BatchOp

variable {i : Fin 32} {c t : Cell 9}


def area (p q : Pair n) : Band n :=
  let product := fun i l : Band n => Band.mk (i.lo*l.lo).down (i.hi*l.hi).up
  ((product p.x q.y).sign q.pos).diff ((product p.y q.x).sign p.pos)

@[simp] theorem area_val (p q : Pair n) :
    (area p q).get j = crossI tScale (p.get j) (q.get j) := by
  simp only [area,crossI,diff_val,sign_val',x_get,y_get,pos_get]
  rfl

def tighten (p q : Pair n) (a b : Band n) (r g : Number n) (det : Band n) : Band n :=
  let m := det.abs.hi
  let m := Number.choose (0 <ᵥ a.lo) (min m ((p.y.hi*g+q.y.hi*r).ceil a.lo)) m
  let m := Number.choose (0 <ᵥ b.lo) (min m ((p.x.hi*g+q.x.hi*r).ceil b.lo)) m
  ⟨max det.lo (-m),min det.hi m⟩

theorem tight_val (p q : Pair n) (a b : Band n) (r g : Number n) (det : Band n) :
    (tighten p q a b r g det).get j = tightenI 1 (p.get j) (q.get j)
      (a.get j) (b.get j) (r.val j) (g.val j) (det.get j) := by
  simp [tighten,tightenI,Band.get,Band.abs,absI]
  split_ifs <;> simp_all

def slab (p q : Pair n) (det m A B : Number n) : Number n :=
  let top := (A*p.x.hi+B*p.y.hi).up
  let f := Number.choose (0 <ᵥ q.x.lo)
    (min top ((m*p.x.hi+B*det).ceil q.x.lo)) top
  Number.choose (0 <ᵥ q.y.lo) (min f ((m*p.y.hi+A*det).ceil q.y.lo)) f

theorem slab_val (p q : Pair n) (det m A B : Number n) :
    (slab p q det m A B).val j = slabBound tScale 1 (p.get j) (q.get j)
      (det.val j) (m.val j) (A.val j) (B.val j) := by
  simp [slab,slabBound]
  split_ifs <;> first | rfl | (exfalso; simp_all)

