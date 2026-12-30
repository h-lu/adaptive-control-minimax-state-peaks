module

public import PeakReview.Proofs.DualForms

/-! Normalized magnitudes in the middle two terminal domains. Each direction is divided by its own sum of magnitudes. Ratios between successive sums remain variables constrained by exact equations. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Dual

namespace Directions

open Quad
local infixl:71 " ⋄ " => Quad.prod


/-- Orientation bits and the comparisons used to remove maxima and absolute values.
The last three flags matter only between two rays with matching orientation. -/
structure Case where
  later : Bool
  plusZ : Bool
  plusV : Bool
  plusX : Bool
  majorZ : Bool
  majorV : Bool
  majorX : Bool
  orderD : Bool
  orderE : Bool
  orderY : Bool
  deriving Repr

def o := Lin.var 0
def z := Lin.var 1
def v := Lin.var 2
def x := Lin.var 3
def a := Lin.var 4
def b := Lin.var 5
def q := Lin.var 6
def g := Lin.var 7
def r := Lin.var 8
def s := Lin.var 9
def F := Lin.var 10
def G := Lin.var 11
def m := Lin.var 12
def n₂ := Lin.var 13
def H := Lin.var 14
def J := Lin.var 15
def U := Lin.var 16
def L := Lin.var 17
def Z := Lin.var 18
def V := Lin.var 19
def X := Lin.var 20
def v₁ := Lin.var 21
def w₁ := Lin.var 22
def x₁ := Lin.var 23
def y₁ := Lin.var 24
def W := Lin.var 28
def Q := Lin.var 29
def t := Lin.var 30
def h := o-z
def w := o-v
def y := o-x

def det (same first : Bool) (i : ℕ) (p u : Lin) :=
  bif same then (bif first then p-u else u-p) else Lin.var i
def Case.D (c : Case) := det (c.plusV == c.plusZ) c.orderD 25 v z
def Case.E (c : Case) := det (c.plusX == c.plusZ) c.orderE 26 x z
def Case.Y (c : Case) := det (c.plusX == c.plusV) c.orderY 27 x v

/-- A row represents the assertion that its real evaluation is nonnegative. -/
def equation (p : Quad) := [p, line (0 • o) - p]
def pad (n : ℕ) (p : Quad) := 1024 • p + line (n • o)
def slack (p : Lin) := pad 1 (line p)

def objective : Quad := a ⋄ (2 • F - 3 • s) + 2 • (b ⋄ G) -
  line (4 • X) - 2 • ((2 • o - a - b) ⋄ t)

def ratios : List Quad :=
  equation (line (W-v₁-w₁)) ++ equation (line (Q-x₁-y₁)) ++
  equation (line v₁-W ⋄ v) ++ equation (line x₁-Q ⋄ x) ++
  equation (V ⋄ W - q ⋄ Z) ++ equation (X ⋄ Q-line V) ++ equation (line t-q ⋄ X)

def widths : List Quad :=
  [line (W-Z),line (Q-V),line (Z-g),line (Z-m),line (Z-n₂),line (H-r),
   line (m-g),line (2 • F-s),line (U-F),line (L-G),
   slack (Z+o-v₁-2 • m),slack (Z+o-w₁-2 • n₂),slack (V-H),slack (V-J),slack (t-s),
   line (3 • X-4 • t),line (2 • t-X),line (4 • t-3 • X-4 • q+3 • o),
   line (X+2 • q-o-2 • t)]

def axis (first : Bool) (i : Lin) := bif first then i else o-i
def big (first : Bool) (i j : Lin) := bif first then i else j

def region (c : Case) : List Quad :=
  let zz := axis c.majorZ z
  let vv := axis c.majorV v
  let xx := axis c.majorX x
  let vv₁ := big c.majorV v₁ w₁
  let xx₁ := big c.majorX x₁ y₁
  let both := [line (xx-X),line (xx₁-V),line (3 • vv-4 • V),q ⋄ vv-line V]
  both ++
    (bif c.later then
     [pad 1 (q ⋄ zz-line Z),pad 4 (line (3 • zz-4 • Z)),
      pad 1 (line (3 • Z)-(2 • o-q) ⋄ zz),line (vv₁-Z),line (q-V)]
    else
     [line (zz-Z),pad 1 (line Z-q ⋄ zz),pad 2 (line (2 • Z-zz)),line (q-2 • V),
      line (W-2 • Z),pad 2 (2 • (q ⋄ vv) - line (2 • V) - V ⋄ q),
      pad 16 (line (9 • vv-16 • V)),pad 2 (line (2 • vv₁-2 • Z)-q ⋄ Z)])

def projection (pos : Bool) (i j : Lin) : List Quad :=
  let y := o-i
  let u := bif pos then b ⋄ y else line (0 • o) - b ⋄ y
  [pad 1 (line j-a ⋄ i+u),pad 1 (line j+a ⋄ i-u),slack (j-a+2 • y),slack (j-b+2 • i)] ++
    (bif pos then [] else [slack (j-a+y),slack (j-b+i),slack (j+o-a-b)])

def inputRows (c : Case) : List Quad :=
  [pad 2 (line (2 • Z - 3 • g - 2 • v₁) + (2 • o-a) ⋄ z + (2 • o-b) ⋄ h),
   pad 2 (line (2 • Z + 2 • o - 3 • g - 2 • v₁)),
   pad 2 (line (3 • o + 2 • Z - a - b - 3 • g - 2 • v₁))] ++
  (bif c.later then [] else
    [pad 1 (line (Z-g-v₁) + (o-a) ⋄ z + (o-b) ⋄ h),slack (Z+2 • o-a-b-g-v₁)])

def detRows (same : Bool) (i j l k u : Lin) : List Quad :=
  [pad 2 ((o-i) ⋄ k+(o-j) ⋄ l-a ⋄ u),pad 2 (i ⋄ k+j ⋄ l-b ⋄ u),
   pad 2 (line (l+k)-(a+b) ⋄ u),pad 2 (line (l+k+o-a-u)),pad 2 (line (l+k+o-b-u)),
   line (o-u),line (i+j-u),line (2 • o-i-j-u),line (u-i+j),line (u+i-j)] ++
    (bif same then [line u] else equation (line (u-i-j)+2 • (i ⋄ j)))


/-- All costs and support bounds in these two lists can be scaled by two.
The caps in the star family are 1-a/2 and 1-b/2. -/
def slab (cost p j d cap : Lin) : List Quad :=
  [slack (o-cost),pad 1 (cap ⋄ p + line d - j ⋄ cost),
   pad 1 (cap ⋄ (o-p)+line d-(o-j) ⋄ cost),pad 2 (line (cap+2 • d-cost))]

def star (cost₂ p j d cap₂ : Lin) : List Quad :=
  [pad 2 ((2 • o-a) ⋄ p+(2 • o-b) ⋄ (o-p)-line cost₂),
   pad 2 (cap₂ ⋄ p+(2 • o-b) ⋄ d-j ⋄ cost₂),
   pad 2 (cap₂ ⋄ (o-p)+(2 • o-a) ⋄ d-(o-j) ⋄ cost₂),
   pad 2 (line (2 • o-cost₂)),pad 4 (line (cap₂+4 • d-cost₂)),
   pad 2 (line (3 • o-a-b-cost₂))]

def R := x₁-V+2 • H
def S := y₁-V+2 • J
def P₂ := 2 • (x₁-V)+3 • r
def mr₂ := 2 • m-g
def hr₂ := 2 • H-r

def singleSecond (cost p d : Lin) : List Quad :=
  [pad 2 ((o-2 • cost) ⋄ z+line d-(w₁-Z) ⋄ p),
   pad 2 ((o-2 • cost) ⋄ h+line d-(w₁-Z) ⋄ (o-p)),
   pad 4 (line (o-2 • cost+2 • d-w₁+Z))]

def directions (cost base low d : Lin) : List Quad :=
  [pad 2 (v ⋄ (base-cost)+line d-low ⋄ x),pad 2 (w ⋄ (base-cost)+line d-low ⋄ y),
   pad 4 (line (base-cost+2 • d-low))]

def supports (c : Case) : List Quad :=
  slab R v z c.D m ++ slab S v z c.D n₂ ++ star P₂ v z c.D mr₂ ++
  slab U x z c.E m ++ star (2 • F) x z c.E mr₂ ++ slab L x z c.E n₂ ++
  star (2 • F) x v c.Y hr₂ ++ slab G x v c.Y J ++
  directions G L (y₁-V) c.Y ++ directions F U (x₁-V+r) c.Y ++
  [pad 2 (c.E ⋄ hr₂+c.Y ⋄ mr₂-c.D ⋄ (2 • F)),pad 1 (c.E ⋄ J+c.Y ⋄ n₂-c.D ⋄ G)] ++
  (bif c.later then [] else singleSecond L x c.E ++ singleSecond S v c.D)

def rows (c : Case) : List Quad :=
  [1048576 • objective + line o] ++ ratios ++ widths ++ region c ++
  projection c.plusZ z g ++ projection c.plusV v r ++ projection c.plusX x s ++ inputRows c ++
  detRows (c.plusV == c.plusZ) v z r g c.D ++ detRows (c.plusX == c.plusZ) x z s g c.E ++
  detRows (c.plusX == c.plusV) x v s r c.Y ++ supports c

