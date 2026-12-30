module

public import PeakReview.Proofs.LaneMeasure

/-! Signed eliminations for older observations and the final pair of directed estimates. -/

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


def directed (f : Number n) (num den : Band n) (det cap low : Number n) (pos : Bool) : Number n :=
  let j := den.switch (0 ≤ᵥ den.hi)
  let m := (num.switch (0 ≤ᵥ den.hi)).sign (!pos)
  let s := det*cap - low*(Number.choose (0 ≤ᵥ low) m.lo m.hi)
  Number.choose ((j.lo ≤ᵥ 0) ∨ᵥ (m.lo <ᵥ 0)) f
    (max (-52428800) (min f (s.ceil (Number.choose (0 ≤ᵥ s) j.lo j.hi))))

@[simp high] theorem pick_either (a b c d x y : Number n) :
    (Number.choose ((a ≤ᵥ b) ∨ᵥ (c <ᵥ d)) x y).val j =
    if a.val j ≤ b.val j ∨ c.val j < d.val j then x.val j else y.val j := by
  simp only [Number.val_choose,Test.val_either,Number.val_le,Number.val_lt,Bool.or_eq_true,
    decide_eq_true_eq]

theorem directed_val (f : Number n) (num den : Band n) (det cap low : Number n) (pos : Bool) :
    (directed f num den det cap low pos).val j = directedI (f.val j) (num.get j)
      (den.get j) (det.val j) (cap.val j) (low.val j) pos := by
  simp only [directed,directedI,pick_either,pick_le,Number.val_max,Number.val_min,
    Number.val_mul,Number.val_diff,Number.val_ceil,← lo_get,← hi_get,switch_val,sign_val',
    Number.val_le,val_0]
  rfl

def axes (f : Number n) (x v : Pair n) (det A B low : Number n) (pos : Bool) : Number n :=
  let g := directed f x.x v.x det B low pos
  directed g (x.y.sign (x.pos == v.pos)) v.y det A low pos

theorem axes_val (f : Number n) (x v : Pair n) (det A B low : Number n) (pos : Bool) :
    (axes f x v det A B low pos).val j = axesI (f.val j) (x.get j) (v.get j)
      (det.val j) (A.val j) (B.val j) (low.val j) pos := by
  simp only [axes,axesI,directed_val,sign_val',pos_get,x_get,y_get]

def older (x z : Pair n) (det w g A B start : Number n) (paired : Bool) : Number n :=
  let u := x.x.hi + x.y.hi
  let p := if paired then (A*x.x.hi+B*x.y.hi).up else u
  let l := w-1048576+g
  let add := fun s => axes p x z det A B (l + if paired then g.half else 0) s +
    axes u x z det 1048576 1048576 l (!s)
  min start (if paired then max (add true) (add false) else add true)

theorem older_val (x z : Pair n) (det w g A B start : Number n) (paired : Bool) :
    (older x z det w g A B start paired).val j = olderI (x.get j) (z.get j)
      (det.val j) (w.val j) (g.val j) (A.val j) (B.val j) (start.val j) paired := by
  cases paired <;> simp [older,olderI,axes_val]

def line (p q : Pair n) (s u : Band n) (d f l A B low : Number n) (pos : Bool) :=
  directed (axes f p q d A B low pos) s u d l low pos

theorem line_val (p q : Pair n) (s u : Band n) (d f l A B low : Number n) (pos : Bool) :
    (line p q s u d f l A B low pos).val j =
      E7.line (p.get j) (q.get j) (s.get j) (u.get j) (d.val j) (f.val j)
        (l.val j) (A.val j) (B.val j) (low.val j) pos := by
  simp only [line,directed_val,axes_val,E7.line]

