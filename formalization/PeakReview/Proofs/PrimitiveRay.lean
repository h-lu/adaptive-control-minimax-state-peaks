module

public import PeakReview.Proofs.FirstFacet

/-! Primitive integer vectors on a common positive ray are equal. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Poly

variable {x y z : HVec n} {s : Simplex n} {w p q : Vec n} {i j k : Fin n} {a b : ℝ}

open Module Submodule

variable {P Q V W : List (HVec n)} {S T : Submodule ℝ (Vec n)} {f u v : HVec n} {r t : Vec n}

def integral (c : ℝ) := ∃ z : ℤ, c = z

def normalized (x : HVec n) := ∀ c : ℝ, (∀ i, integral (c*x i)) → integral c

theorem integral.abs_scale {z : ℤ} (h : integral (a*z)) : integral (a*z.natAbs) := by
  obtain ⟨k,hk⟩ := h
  have eq : (z.natAbs:ℝ) = |(z:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [eq]
  rcases le_total 0 (z:ℝ) with hz|hz
  · rw [abs_of_nonneg hz];exact ⟨_,hk⟩
  exact ⟨-k,by rw [abs_of_nonpos hz,mul_neg,hk,Int.cast_neg]⟩

theorem integral.gcd {d k : ℕ} (hd : integral (a*d)) (hk : integral (a*k)) :
    integral (a*d.gcd k) := by
  obtain ⟨i,hi⟩ := hd
  obtain ⟨j,hj⟩ := hk
  refine ⟨i*d.gcdA k+j*d.gcdB k,?_⟩
  rw [←Int.cast_natCast,Nat.gcd_eq_gcd_ab]
  push_cast
  rw [←hi,←hj];ring

theorem gcd_integral (l : List ℤ) (k : ℕ) (hk : integral (a*k))
    (hl : ∀ z ∈ l, integral (a*z)) :
    integral (a*(l.foldl (fun d v => Nat.gcd d v.natAbs) k:ℕ)) := by
  induction l generalizing k with
  | nil => exact hk
  | cons z l ih =>
    exact ih _ (hk.gcd (hl z (List.mem_cons_self ..)).abs_scale)
      (fun v hv => hl v (List.mem_cons_of_mem _ hv))

theorem normalized_at_one (h : x i = 1) : normalized x := by
  intro c hc;simpa [h] using hc i

theorem normalized_prim (h : 0 < x i) : normalized (primH x) := by
  intro c hc
  let d := (List.ofFn x).foldl (fun k v => Nat.gcd k v.natAbs) 0
  have dx (j) : (d:ℤ) ∣ x j := Int.natCast_dvd.mpr
    ((gcd_dvd (List.ofFn x) 0).2 _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  have hd : d ≠ 0 := by
    intro he
    have hh := dx i
    rw [he,Int.natCast_zero,zero_dvd_iff] at hh
    exact h.ne' hh
  have hp : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  have he (j) : (x j:ℝ) = (d:ℝ)*(primH x j:ℝ) := by
    change _ = (d:ℝ)*((if d ≤ 1 then x else fun t => x t/(d:ℤ)) j:ℝ)
    split
    · next h₁ => rw [show d=1 by omega,Nat.cast_one,one_mul]
    exact_mod_cast (Int.mul_ediv_cancel' (dx j)).symm
  have hi : integral (c/d*(d:ℝ)) := by
    apply gcd_integral (List.ofFn x) 0 (by exact ⟨0,by simp⟩)
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    rw [he,←mul_assoc,div_mul_cancel₀ _ hp]
    exact hc j
  rwa [div_mul_cancel₀ _ hp] at hi

theorem scale_ge (hx : normalized x) (ha : 0 < a) (h : a • realVec x = realVec y) : 1 ≤ a := by
  obtain ⟨k,rfl⟩ := hx a (fun i => ⟨y i,congrFun h i⟩)
  have hp : 0 < k := Int.cast_pos.mp ha
  exact_mod_cast (show 1 ≤ k by omega)

theorem unique_ray (hx : normalized x) (hy : normalized y)
    (ha : 0 < a) (h : a • realVec x = realVec y) : x = y := by
  have hl := scale_ge hx ha h
  have hu := scale_ge hy (inv_pos.mpr ha) (show a⁻¹ • realVec y = realVec x by
    rw [←h,inv_smul_smul₀ ha.ne'])
  have he : a = 1 := le_antisymm ((one_le_inv₀ ha).mp hu) hl
  rw [he,one_smul] at h
  exact funext (fun i => Int.cast_injective (α := ℝ) (congrFun h i))

