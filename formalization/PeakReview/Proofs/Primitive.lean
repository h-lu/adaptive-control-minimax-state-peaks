module

public import Statement

/-! Primitive homogeneous reduction preserves the oriented ray. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Poly

variable {x y z : HVec n} {s : Simplex n} {w p q : Vec n} {i j k : Fin n} {a b : ℝ}

def realVec (x : HVec n) : Vec n := fun i => (x i:ℝ)

@[simp] theorem realVec_at (x : HVec n) (i) : realVec x i = (x i:ℝ) := rfl
@[simp] theorem scaled (c : ℤ) (x : HVec n) : realVec (hscale c x) = (c:ℝ) • realVec x := by
  ext i;change ((c*x i:ℤ):ℝ) = (c:ℝ)*(x i:ℝ);rw [Int.cast_mul]
@[simp] theorem plus (x y : HVec n) : realVec (x+y) = realVec x+realVec y := by ext; simp
@[simp] theorem minus (x y : HVec n) : realVec (x-y) = realVec x-realVec y := by ext;simp
@[simp] theorem real_zero : realVec (0 : HVec n) = 0 := by ext;simp

theorem gcd_dvd (l : List ℤ) (d : ℕ) :
    let g := l.foldl (fun a b => Nat.gcd a b.natAbs) d
    g ∣ d ∧ ∀ k ∈ l, g ∣ k.natAbs := by
  induction l generalizing d with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hd,hk⟩ := ih (Nat.gcd d a.natAbs)
    refine ⟨hd.trans (Nat.gcd_dvd_left ..),?_⟩
    intro k h
    rcases List.mem_cons.mp h with rfl|h
    · exact hd.trans (Nat.gcd_dvd_right ..)
    exact hk _ h

theorem primitive (x : HVec n) : ∃ c : ℝ, 0 < c ∧ realVec x = c • realVec (primH x) := by
  unfold primH
  let d := (List.ofFn x).foldl (fun a b => Nat.gcd a b.natAbs) 0
  dsimp only
  split
  · exact ⟨1,zero_lt_one,(one_smul _ _).symm⟩
  next hn =>
    have hp : 0 < d := lt_trans Nat.zero_lt_one (lt_of_not_ge hn)
    refine ⟨d,by exact_mod_cast hp,?_⟩
    ext i
    have hh : (d:ℤ) ∣ x i := Int.natCast_dvd.mpr
      ((gcd_dvd (List.ofFn x) 0).2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    change (x i:ℝ) = (d:ℝ)*((x i/d:ℤ):ℝ)
    exact_mod_cast (Int.mul_ediv_cancel' hh).symm

theorem primitive_pos (h : 0 < x i) : 0 < primH x i := by
  obtain ⟨c,hc,he⟩ := primitive x
  have hh : 0 < realVec x i := Int.cast_pos.mpr h
  rw [he,Pi.smul_apply,smul_eq_mul] at hh
  exact Int.cast_pos.mp (pos_of_mul_pos_right hh hc.le)

theorem hdot (x y : HVec n) : (hdProd x y:ℝ) = realVec x ⬝ᵥ realVec y := by
  simp only [hdProd,←List.ofFn_eq_map,List.sum_ofFn,dotProduct,realVec_at,Int.cast_sum,Int.cast_mul]

