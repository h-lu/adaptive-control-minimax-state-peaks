module

public import PeakReview.Proofs.ThirdStart

/-! Sum and maximum cuts for the three full-observation domains. -/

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

namespace E7

local notation "N₀" => tScale
variable {J I : ZI} {i : Fin 32} {j : Fin 2} {p : Bool}

def need (D : ℕ) (Z : ZI) :=
  if D=1 then 2*N₀ else 2*N₀+2*N₀*N₀/Z.hi

def fullZ (D : ℕ) (P : Ray) (Z : ZI) :=
  if D=1 then minNormI (limitRay P (roundUp (N₀*N₀) Z.lo)) N₀ else P

def fullQ (D : ℕ) (P Q : Ray) (Z : ZI) :=
  let lo := max P.x.lo P.y.lo
  if D=1 then (if 0 < lo then capI Z (roundUp (N₀*N₀) lo) else Z)
    else raiseI Z (2*N₀*N₀/(Q.x.hi+Q.y.hi-2*N₀))

def fullV (Q : Ray) (k : ℤ) (Z : ZI) :=
  minNormI (minSumI Q k) (N₀+Z.lo/2)

def capQ (Q : Ray) (Z : ZI) := capI Z (2*(max Q.x.hi Q.y.hi-N₀))

theorem need_le (ht : termDomain D H) (hd : D ≠ 2) (hq : holdsI N₀ Z H.q) :
    (need D Z:ℝ) ≤ N₀*oneNorm H.v := by
  have h := data ht
  unfold need
  split
  · next he =>
    rw [Int.cast_mul,Int.cast_ofNat,mul_comm]
    exact mul_le_mul_of_nonneg_left ((start_cases ht).2.1 he).2.2 (num tpos).le
  next he =>
    have hh := (start_cases ht).2.2.2 hd he
    have hp : 0 ≤ 2/H.q := (div_pos (by norm_num) h.qpos).le
    have h₁ := product_lo tpos h.qpos hq.2 hp (k := 2)
      (by rw [mul_div_cancel₀ _ h.qpos.ne'];norm_num)
    rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    linarith only [h₁,mul_le_mul_of_nonneg_left hh (num tpos).le]

theorem full_z (ht : termDomain D H) (hz : rayIn N₀ P H.z)
    (hq : holdsI N₀ Z H.q) (hs : sub (termQ D) Z) :
    rayIn N₀ (fullZ D P Z) H.z ∧ raySub P (fullZ D P Z) := by
  unfold fullZ
  split
  · next he =>
    have h := data ht
    obtain ⟨hl,hu,_⟩ := (start_cases ht).2.1 he
    have hx : H.q*‖H.z‖ ≤ 1 := by rw [mul_comm];exact (le_div_iff₀ h.qpos).mp hu
    have hp : 0 < Z.lo := lt_of_lt_of_le (by decide : 0 < N₀/4) (modest hs).1
    have hc := limit tpos hz (reciprocal_hi tpos hp hq.1 (norm_nonneg _) hx)
    have hm := min_norm tpos hc.1 (le_mul_of_one_le_right (num tpos).le hl)
    exact ⟨hm.1,hc.2.trans hm.2⟩
  exact ⟨hz,raySub.refl _⟩

theorem full_q (ht : termDomain D H) (hd : D ≠ 2) (hz : rayIn N₀ P H.z)
    (hv : rayIn N₀ Q H.v) (hq : holdsI N₀ Z H.q) :
    holdsI N₀ (fullQ D P Q Z) H.q ∧ sub Z (fullQ D P Q Z) := by
  simp only [fullQ]
  have h := data ht
  split
  · next he =>
    have hx : ‖H.z‖*H.q ≤ 1 := (le_div_iff₀ h.qpos).mp ((start_cases ht).2.1 he).2.1
    split
    · next hh =>
      exact ⟨cap hq (reciprocal_hi tpos hh (norm_bounds tpos hz).2.1 h.qpos.le hx),sub.cap _ _⟩
    exact ⟨hq,sub.refl _⟩
  next he =>
    exact ⟨raise hq (length_low h.qpos ((start_cases ht).2.2.2 hd he) (sum_hi hv) tpos),
      sub.raise _ _⟩

theorem full_v (ht : termDomain D H) (hd : D ≠ 2) (hv : rayIn N₀ Q H.v)
    (hq : holdsI N₀ Z H.q) (hk : (k:ℝ) ≤ N₀*oneNorm H.v) :
    rayIn N₀ (fullV Q k Z) H.v ∧ raySub Q (fullV Q k Z) := by
  have hu := min_sum hv hk
  have hl : ((N₀+Z.lo/2:ℤ):ℝ) ≤ N₀*‖H.v‖ := by
    rw [Int.cast_add]
    linarith only [half_down hq.1,mul_le_mul_of_nonneg_left
      ((start_cases ht).2.2.1 hd) (num tpos).le]
  have hm := min_norm tpos hu.1 hl
  exact ⟨hm.1,hu.2.trans hm.2⟩

theorem cap_q (ht : termDomain D H) (hd : D ≠ 2) (hv : rayIn N₀ Q H.v)
    (hq : holdsI N₀ Z H.q) : holdsI N₀ (capQ Q Z) H.q ∧ sub Z (capQ Q Z) := by
  have hu : (N₀:ℝ)*‖H.v‖ ≤ ((max Q.x.hi Q.y.hi:ℤ):ℝ) := (norm_bounds tpos hv).2.2
  refine ⟨cap hq ?_,sub.cap _ _⟩
  rw [Int.cast_mul,Int.cast_ofNat,Int.cast_sub]
  linarith only [hu,mul_le_mul_of_nonneg_left ((start_cases ht).2.2.1 hd) (num tpos).le]

