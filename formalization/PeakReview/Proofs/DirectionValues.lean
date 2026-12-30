module

public import PeakReview.Proofs.ViewData

/-! Real values attached to an open cell. The signs and the three comparison bits are retained separately. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


/-- Absolute determinant of two rays whose coordinate sums are one. -/
def gap (same : Bool) (p q : ℝ) := bif same then |p-q| else p+q-2*p*q

def ratioZ (c : Cell 9) : ℝ := M₀ / zlen c
def ratioV (c : Cell 9) (u : E7.Last) : ℝ := u.S.q.lo / vlen c
def ratioX (c : Cell 9) (u : E7.Last) : ℝ := u.S.q.lo / xlen c

def crossD (i : Fin 32) (c : Cell 9) :=
  gap (posBit i.val 1 == posBit i.val 2) (vdir c) (zdir c)
def crossE (i : Fin 32) (c : Cell 9) :=
  gap (posBit i.val 0 == posBit i.val 2) (xdir c) (zdir c)
def crossY (i : Fin 32) (c : Cell 9) :=
  gap (posBit i.val 0 == posBit i.val 1) (xdir c) (vdir c)

def scenario (i : Fin 32) (c : Cell 9) :=
  Dual.Directions.which i.val (zdir c) (vdir c) (xdir c)

def point (i : Fin 32) (c : Cell 9) (u : E7.Last) : Dual.Point
  | 0 => 1
  | 1 => zdir c
  | 2 => vdir c
  | 3 => xdir c
  | 4 => costA u
  | 5 => costB u
  | 6 => param u
  | 7 => u.S.w.g / zlen c
  | 8 => u.S.r / vlen c
  | 9 => u.s / xlen c
  | 10 => u.F₃ / xlen c
  | 11 => u.G₃ / xlen c
  | 12 => u.S.w.m / zlen c
  | 13 => u.S.w.n₂ / zlen c
  | 14 => u.h / vlen c
  | 15 => u.j / vlen c
  | 16 => u.two.rawF / xlen c
  | 17 => u.two.second / xlen c
  | 18 => ratioZ c
  | 19 => ratioV c u
  | 20 => ratioX c u
  | 21 => (c 2).hi / zlen c
  | 22 => (c 3).hi / zlen c
  | 23 => (c 4).hi / vlen c
  | 24 => (c 5).hi / vlen c
  | 25 => crossD i c
  | 26 => crossE i c
  | 27 => crossY i c
  | 28 => vlen c / zlen c
  | 29 => xlen c / vlen c
  | 30 => param u * ratioX c u
  | _ => 0


open Mesh.Dual Mesh.Dual.Directions

theorem proper_of_extent (h : extent (point i c u) (scenario i c)) :
    Proper (point i c u) := by
  refine ⟨?_,rfl⟩
  intro j
  by_cases hj : j < 32
  · have hl := (Nat.cast_nonneg (α := ℝ) _).trans (h j hj).1
    exact nonneg_of_mul_nonneg_right hl (by norm_num [scale])
  have hh : point i c u j = 0 := by unfold point; split <;> first | rfl | omega
  exact hh.ge

theorem okMore {p : Dual.Point} {a b : List Quad} :
    Satisfies p (a++b) ↔ Satisfies p a ∧ Satisfies p b := by
  simp only [Satisfies,List.mem_append,or_imp,forall_and]

theorem okCons {p : Dual.Point} {a : Quad} {b : List Quad} :
    Satisfies p (a::b) ↔ 0 ≤ a.val p ∧ Satisfies p b := by
  simp only [Satisfies,List.mem_cons,or_imp,forall_and,forall_eq]

theorem okNil {p : Dual.Point} : Satisfies p [] := fun _ h => (List.not_mem_nil h).elim

theorem l_add (p : Dual.Point) (a b : Lin) : (a+b).val p = a.val p + b.val p := rfl
theorem l_sub (p : Dual.Point) (a b : Lin) : (a-b).val p = a.val p - b.val p := rfl
theorem l_smul (p : Dual.Point) (k : ℕ) (a : Lin) : (k • a).val p = k * a.val p := rfl
theorem q_add (p : Dual.Point) (a b : Quad) : (a+b).val p = a.val p + b.val p := rfl
theorem q_sub (p : Dual.Point) (a b : Quad) : (a-b).val p = a.val p - b.val p := rfl
theorem q_smul (p : Dual.Point) (k : ℕ) (a : Quad) : (k • a).val p = k * a.val p := rfl

theorem okEq {p : Dual.Point} {a : Quad} :
    Satisfies p (equation a) ↔ a.val p = 0 := by
  simp only [equation,okCons,okNil,and_true,q_sub,Quad.val,l_smul,Nat.cast_zero,zero_mul,
    zero_sub,neg_nonneg]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

theorem val_pad {p : Dual.Point} {a : Quad} {k : ℕ} (hp : p 0 = 1) :
    0 ≤ (pad k a).val p ↔ -(k:ℝ)/1024 ≤ a.val p := by
  change 0 ≤ ((1024:ℕ):ℝ)*a.val p + (k:ℝ)* p 0 ↔ _
  rw [hp];push_cast;constructor <;> intro h <;>linarith

theorem eval_det {e : Dual.Point} {j : ℕ} {p q : Lin} {same : Bool}
    (he : e (j%32) = gap same (p.val e) (q.val e)) :
    (Dual.Directions.det same (orderedPair (p.val e) (q.val e) same) j p q).val e =
      gap same (p.val e) (q.val e) := by
  cases same
  · exact he
  by_cases hl : q.val e ≤ p.val e
  · simp [Dual.Directions.det,orderedPair,hl,gap,l_sub,abs_of_nonneg (sub_nonneg.mpr hl)]
  simp [Dual.Directions.det,orderedPair,hl,gap,l_sub,abs_of_neg (sub_neg.mpr (lt_of_not_ge hl))]

theorem eval_D : (scenario i c).D.val (point i c u) = crossD i c :=
  eval_det (e := point i c u) (p := v) (q := z) (j := 25) (same := posBit i.val 1 == posBit i.val 2) rfl
theorem eval_E : (scenario i c).E.val (point i c u) = crossE i c :=
  eval_det (e := point i c u) (p := x) (q := z) (j := 26) (same := posBit i.val 0 == posBit i.val 2) rfl
theorem eval_Y : (scenario i c).Y.val (point i c u) = crossY i c :=
  eval_det (e := point i c u) (p := x) (q := v) (j := 27) (same := posBit i.val 0 == posBit i.val 1) rfl

