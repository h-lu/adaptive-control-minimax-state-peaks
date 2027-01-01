module

public import PeakReview.PlanarProof.LongReal

/-! The first two mixed domains. Variables z and v give the first
magnitudes on unit rays. Z and T are inverse lengths. The three signed
support values have been shifted by one in the nonnegative coordinates.
Faces 1 and 2 use a coordinate attaining the upper bound. Face 0 uses
the box maximum. No such distinction is needed in domain 1. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Observation
open Mesh Mesh.Dual Mesh.Dual.Directions Quad
local infixl:71 " ⋄ " => Quad.prod

def frame (i k : ℕ) : Case :=
  ⟨decide (i/4=1),posBit i 1,posBit i 0,true,posBit k 1,posBit k 2,true,
    posBit k 0,true,true⟩

def possibleCase (c : Case) :=
  possible (c.plusV == c.plusZ) c.majorV c.majorZ c.orderD

def rel (c : Case) := c.plusV == c.plusZ

def T := Directions.V
def gamma := m
def priceH := Directions.H-o
def priceK := J-o
def priceU := U-o
def priceR := L

def centered (sg : Bool) := bif sg then Z+v₁ else Z-v₁

def objective₁ : Quad :=
  a ⋄ (F-r)+b ⋄ G-line (2 • T)-(2 • o-a-b) ⋄ t

def balance : List Quad :=
  equation (T ⋄ (v₁+w₁)-line Z) ++ equation (line v₁-(v₁+w₁) ⋄ v) ++
  equation (T ⋄ v₁-Z ⋄ v) ++ equation (T ⋄ w₁-Z ⋄ w) ++
  equation (gamma ⋄ (v₁+w₁)-line g) ++ equation (line t - q ⋄ T) ++
  equation (line (priceH+priceK-2 • priceR))

def inputs (c : Case) : List Quad :=
  let zz := Directions.axis c.majorZ z
  let vv := Directions.axis c.majorV v
  [line (Z-g),line (3 • T-4 • r),line (zz-Z),line (6 • Z-zz),line (4 • vv-5 • T),
   line (o+Z-v₁-g)-a ⋄ z-b ⋄ h,line (o+Z-w₁),line (o+Z-v₁)-2 • (a ⋄ z),
   line (o+Z-v₁)-2 • (b ⋄ h),line (v₁+w₁-2 • Z)]

def costs (c : Case) : List Quad :=
  [line (o-r-F),line (2 • o-2 • F)-a ⋄ v-b ⋄ w,
   line (2 • Z-g+4 • c.D-2 • F)-(a+b) ⋄ c.D,line (Z+2 • c.D-G),
   line (o-2 • G+2 • c.D+Z-w₁),line (T-gamma),
   line (F-2 • gamma)+6 • ((o-b) ⋄ T)]

def parameter (d : Bool) : List Quad :=
  [2 • (a ⋄ (F-r)+b ⋄ G-line (2 • T))-(2 • o-a-b) ⋄ T,
   a ⋄ F+b ⋄ G-line (2 • T)-(2 • o-b) ⋄ r,
   line (t-r),line (3 • T-4 • t),line (2 • t-T)] ++
  (bif d then
     [line (56 • t+9 • o-42 • T-12 • q),
      line (14 • T+6 • q-3 • o-28 • t),
      q ⋄ priceR - line (2 • t+2 • T),line (3 • priceR-14 • T)]
   else [line (8 • t+3 • o-6 • T-4 • q),line (2 • T+2 • q-o-4 • t)])

def coefficient (positive major : Bool) (j : Lin) : List Quad :=
  let ma := big major a b
  let mi := big major b a
  [line (2 • j-ma+mi)] ++ (bif positive then [] else [line (2 • j-ma)])

def crossRows (d : Lin) : List Quad :=
  [w ⋄ g+h ⋄ r-a ⋄ d,v ⋄ g+z ⋄ r-b ⋄ d,line (r+g)-(a+b) ⋄ d,
   line (r+g+o-a-d),line (r+g+o-b-d)]

def limits (p j k d : Lin) : List Quad :=
  [(2 • Z-g) ⋄ p+(2 • o-k) ⋄ d-2 • (j ⋄ F),Z ⋄ p+line d-j ⋄ G,
    (o-2 • G) ⋄ j+line d+(Z-w₁) ⋄ p]

def boundH (sg : Bool) (p j d : Lin) := centered sg ⋄ p+line d-j ⋄ priceH

def supports (sg : Bool) (p j k d : Lin) : List Quad :=
  [boundH sg p j d,centered (!sg) ⋄ p+line d-j ⋄ priceK,
   (centered sg-g) ⋄ p+(o-k) ⋄ d-j ⋄ priceU,
   Z ⋄ p+line d-j ⋄ priceR,(o-2 • priceR) ⋄ j+line d+(Z-v₁) ⋄ p]

def choice (c : Case) : List Quad :=
  [line (priceR-F-r),line (priceH-priceU-r),line (o-priceU)-a ⋄ v-b ⋄ w,
   line (Z+2 • c.D-priceR),line (o-2 • priceR+2 • c.D+Z-v₁)] ++
  (bif c.later then [line (priceU+priceK-2 • F)]
   else [line (2 • priceU+priceK-priceH-2 • F),line (priceU+priceK-2 • F-r)])

def sideRows (c : Case) (sg : Bool) (first : Bool) :=
  bif rel c then
    let u := centered sg
    let h := line (priceH-u-c.D)
    [line (o-u),line (priceH-u),bif first == c.orderD then h-u ⋄ c.D else h+u ⋄ c.D]
  else []

def faces (c : Case) (sg : Bool) : ℕ → List Quad
  | 0 => equation (line (priceH-o))
  | 1 => equation (boundH sg v z c.D) ++ sideRows c sg true
  | 2 => equation (boundH (sg == rel c) w h c.D) ++ sideRows c sg false
  | _ => []

def kernelRows (c : Case) (sg : Bool) (face : ℕ) :=
  [objective₁] ++ balance ++ inputs c ++ costs c ++ parameter c.later ++
  RayRows.proj c.plusZ z g ++ RayRows.proj c.plusV v r ++
  coefficient c.plusZ c.majorZ g ++ coefficient c.plusV c.majorV r ++
  RayRows.area (rel c) v z c.D ++ Middle.extra (rel c) c.majorV c.majorZ v z c.D ++
  crossRows c.D ++ limits v z b c.D ++ limits w h a c.D ++
  supports sg v z b c.D ++ supports (sg == rel c) w h a c.D ++ choice c ++ faces c sg face

def regionRows : List Quad :=
  [line (25 • a-24 • o),line (5 • b-4 • o),line (v₁-Z),line (10 • w₁-11 • Z),
   line (9 • Z-5 • w₁),line (20 • w₁-21 • h),line (7 • h-5 • w₁),
   line (20 • v₁-13 • Z)-20 • ((o-a) ⋄ z+(o-b) ⋄ h)]

def low (c : Case) : ℕ → ℕ
  | 0 => 32768
  | 1 => bif c.majorZ then 16384 else 0
  | 2 => bif c.majorV then 16384 else 0
  | 6 => 16384
  | 18 => 2730
  | 19 => 1260
  | _ => 0

def high (c : Case) : ℕ → ℕ
  | 0 | 4 | 5 | 7 | 10 | 11 | 17 | 18 | 25 => 32768
  | 1 => bif c.majorZ then 32768 else 16384
  | 2 => bif c.majorV then 32768 else 16384
  | 6 => 24576
  | 8 | 30 => bif c.later then 5267 else 12288
  | 12 | 19 => bif c.later then 7022 else 16384
  | 14 | 15 | 16 | 21 | 22 => 65536
  | _ => 0

def sheet (c : Case) (sg : Bool) (face n : ℕ) : Sheet where
  lo := low c
  hi := high c
  rows := kernelRows c sg face ++ (if n < 8 then
    regionRows.take n ++ [line (0 • o) - regionRows[n]?.getD (line o)] else [])

def near (i k : ℕ) (sg : Bool) (face : ℕ) :=
  decide (i = 0 ∧ 6 ≤ k ∧ 0 < face) && !sg

def Covered (i : Fin 12) := ∀ k : Fin 8, possibleCase (frame i.val k.val) →
  ∀ sg : Bool, ∀ j : Fin 4, (if i.val/4 = 1 then j.val = 3 else j.val < 3) →
    if near i.val k.val sg j.val then
      ∀ n : Fin 8, (sheet (frame i.val k.val) sg j.val n.val).Closed
    else (sheet (frame i.val k.val) sg j.val 8).Closed

end StatePeaks.Proof.PlanarProof.Observation
