module

public import PeakReview.PlanarProof.RayRows
public import PeakReview.PlanarProof.TightMiddle

/-! Terminals with a long second vector. All three directions are
normalized by their own sums of magnitudes. The smaller range of the
parameter is encoded by the bit u. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Long
open Mesh Mesh.Dual Mesh.Dual.Directions Quad
local infixl:71 " ⋄ " => Quad.prod

def widths₀ : List Quad :=
  [line (W-Z),line (Q-Directions.V),line (Z-g),line (Z-m),line (Z-n₂),line (Directions.H-r),
   line (m-g),line (Directions.V-Directions.H),line (Directions.V-J),line (t-s),
   line (o+Z-v₁-2 • m),line (o+Z-w₁-2 • n₂)]

def longInput : List Quad :=
  [line (q-Z),q ⋄ (W-2 • Z)-line (2 • Z),
   line (o+Z-v₁-g)-a ⋄ z-b ⋄ h,line (o+Z-v₁)-2 • (a ⋄ z),line (o+Z-v₁)-2 • (b ⋄ h),
   2 • ((o+Z) ⋄ Directions.V) - q ⋄ Z]

def rangeRows (u : Bool) : List Quad :=
  let l := bif u then 1 else 2
  let k := bif u then 2 else 3
  let M := bif u then 2 else 1
  [line (k • X-4 • t),line (4 • t-l • X),line (4 • t-k • X-4 • q+k • o),
   line (l • X+4 • q-l • o-4 • t),line (M • Z-z),line (M • Z-h),
   line (k • W-(2*k+8) • Z),line (k • (v₁+o)-(k+8) • Z),
   line (k • (w₁+o)-(k+8) • Z),
   line ((k+l) • (4 • q)-(k*l) • o-32 • Directions.V)-32 • (q ⋄ Directions.V)]

def measures (B C d : Lin) : List Quad :=
  [m ⋄ B+line d-C ⋄ R,n₂ ⋄ B+line d-C ⋄ S,
   (o-2 • R) ⋄ C+line d-(v₁-Z) ⋄ B,(o-2 • S) ⋄ C+line d-(w₁-Z) ⋄ B]

def separation (B C k d : Lin) : List Quad :=
  [(2 • Directions.H-r) ⋄ B+(2 • o-k) ⋄ d-2 • (C ⋄ F),J ⋄ B+line d-C ⋄ G]

def prices (c : Case) : List Quad :=
  [line (o-R),line (o-S),line (2 • o-2 • F)-a ⋄ x-b ⋄ y] ++
  measures v z c.D ++ measures w h c.D ++
  separation x v b c.Y ++ separation y w a c.Y

def together (c : Case) : List Quad :=
  [mr₂ ⋄ x+(2 • o-b) ⋄ c.E-2 • (z ⋄ F),n₂ ⋄ x+line c.E-z ⋄ G,
   mr₂ ⋄ y+(2 • o-a) ⋄ c.E-2 • (h ⋄ F),n₂ ⋄ y+line c.E-h ⋄ G,
   c.E ⋄ hr₂+c.Y ⋄ mr₂-2 • (c.D ⋄ F), c.E ⋄ J+c.Y ⋄ n₂-c.D ⋄ G]

def low (u : Bool) (c : Case) : ℕ → ℕ
  | 0 => 32768
  | 1 => bif c.majorZ then 16384 else 0
  | 2 => bif c.majorV then 16384 else 0
  | 3 => bif c.majorX then 16384 else 0
  | 6 | 18 => bif u then 8192 else 16384
  | 19 | 29 => bif u then 819 else 2730
  | 20 => bif u then 390 else 1213
  | 28 => bif u then 49152 else 76458
  | _ => 0

def high (u : Bool) (c : Case) : ℕ → ℕ
  | 1 => bif c.majorZ then 32768 else 16384
  | 2 => bif c.majorV then 32768 else 16384
  | 3 => bif c.majorX then 32768 else 16384
  | 6 | 7 | 12 | 13 | 18 | 30 => bif u then 16384 else 24576
  | 8 | 14 | 15 | 19 => bif u then 2731 else 5267
  | 16 | 17 | 31 => 0
  | 21 | 22 => bif u then 49152 else 57344
  | 23 | 24 => bif u then 35499 else 38035
  | 28 => bif u then 98304 else 114688
  | 29 => bif u then 70998 else 76069
  | _ => 32768

def sheet (u : Bool) (c : Case) : Sheet where
  lo := low u c
  hi := high u c
  rows := [objective] ++ ratios ++ widths₀ ++ longInput ++ rangeRows u ++
    RayRows.proj c.plusZ z g ++ RayRows.proj c.plusV v r ++ RayRows.proj c.plusX x s ++
    RayRows.area (c.plusV == c.plusZ) v z c.D ++
    RayRows.area (c.plusX == c.plusV) x v c.Y ++ prices c ++
    RayRows.area (c.plusX == c.plusZ) x z c.E ++ together c ++
    Middle.extra (c.plusV == c.plusZ) c.majorV c.majorZ v z c.D ++
    Middle.extra (c.plusX == c.plusZ) c.majorX c.majorZ x z c.E ++
    Middle.extra (c.plusX == c.plusV) c.majorX c.majorV x v c.Y

theorem max_hi (u : Bool) (c : Case) (i : Fin 32) : (sheet u c).hi i.val ≤ 5*scale := by
  dsimp only [sheet,high]
  split <;> simp only [Bool.cond_eq_ite,scale] <;> (try split_ifs) <;> decide

def Covered (i : Fin 32) : Prop := ∀ k : Fin 64, allowed (config i.val k.val) →
  (sheet (decide (i.val/8=3)) (config i.val k.val)).Closed

end StatePeaks.Proof.PlanarProof.Long
