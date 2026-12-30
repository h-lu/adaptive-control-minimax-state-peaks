module

public import PeakReview.Proofs.ReciprocalGrid

/-! The positive lower norm in domain three justifies all initial divisions. -/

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

def preQ (P : Ray) (Z : ZI) :=
  let lo := max P.x.lo P.y.lo
  if 0 < lo then raiseI Z (2*N₀-roundUp (3*N₀*N₀) lo) else Z

def thirdQ (P : Ray) (Z : ZI) := raiseI (preQ P Z) (N₀*N₀/max P.x.hi P.y.hi)
def thirdZ (P : Ray) (Y : ZI) :=
  minNormI (limitRay P (roundUp (3*N₀*N₀) (2*N₀-Y.hi))) (N₀*N₀/Y.hi)

def initial (H : Later) (D : ℕ) (P Q : Ray) (Z : ZI) :=
  ∃ P' Q' Z', termStart D P Q Z = some (P',Q',Z') ∧
    rayIn N₀ P' H.z ∧ raySub P P' ∧ rayIn N₀ Q' H.v ∧ raySub Q Q' ∧
    holdsI N₀ Z' H.q ∧ sub Z Z'

theorem third_q (ht : termDomain 2 H) (hz : rayIn N₀ P H.z) (hq : holdsI N₀ Z H.q) :
    0 < max P.x.hi P.y.hi ∧ holdsI N₀ (thirdQ P Z) H.q ∧ sub Z (thirdQ P Z) := by
  obtain ⟨hl,hu,_⟩ := (start_cases ht).1 rfl
  have h := data ht
  have hv := norm_bounds tpos hz
  have hp := (one_div_pos.mpr h.qpos).trans_le hl
  have he := q_hi_pos tpos hp hv.2
  have hh : ‖H.z‖*(2-H.q) ≤ 3 := (le_div_iff₀ (by linarith [h.qrange.2])).mp hu
  have hlow : 1 ≤ ‖H.z‖*H.q := (div_le_iff₀ h.qpos).mp hl
  obtain ⟨h₁,h₂⟩ : holdsI N₀ (preQ P Z) H.q ∧ sub Z (preQ P Z) := by
    simp only [preQ]
    split
    · next hv₀ =>
      have hu := product_hi tpos hv₀ hv.2.1 (b := 2-H.q) (k := 3)
        (by linarith [h.qrange.2]) (by simpa using hh)
      refine ⟨raise hq ?_,sub.raise _ _⟩
      rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat];linarith only [hu]
    exact ⟨hq,sub.refl _⟩
  exact ⟨he,raise h₁ (reciprocal_lo tpos hp hv.2.2 h.qpos.le hlow),h₂.trans (sub.raise ..)⟩

theorem third_z (ht : termDomain 2 H) (hz : rayIn N₀ P H.z)
    (hq : holdsI N₀ Z H.q) (hs : sub (termQ 2) Z) :
    rayIn N₀ (thirdZ P Z) H.z ∧ raySub P (thirdZ P Z) := by
  obtain ⟨hl,hu,_⟩ := (start_cases ht).1 rfl
  have h := data ht
  have hp : 0 < 2*N₀-Z.hi :=
    sub_pos.mpr ((modest hs).2.trans_lt (by decide : 3*N₀/4 < 2*N₀))
  have hh : (2-H.q)*‖H.z‖ ≤ 3 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by linarith [h.qrange.2])).mp hu
  have hhigh := product_hi tpos hp (a := 2-H.q)
    (by rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat];linarith only [hq.2])
    (norm_nonneg H.z) (k := 3) (by simpa using hh)
  have hlow : 1 ≤ H.q*‖H.z‖ := by rw [mul_comm];exact (div_le_iff₀ h.qpos).mp hl
  have hc := limit tpos hz hhigh
  have hm := min_norm tpos hc.1 (reciprocal_lo tpos h.qpos hq.2 (norm_nonneg _) hlow)
  exact ⟨hm.1,hc.2.trans hm.2⟩

theorem start_third (ht : termDomain 2 H) (hz : rayIn N₀ P H.z) (hv : rayIn N₀ Q H.v)
    (hq : holdsI N₀ Z H.q) (hs : sub (termQ 2) Z) : initial H 2 P Q Z := by
  obtain ⟨hu,hq',sq⟩ := third_q ht hz hq
  obtain ⟨hz',sz⟩ := third_z ht hz hq' (hs.trans sq)
  obtain ⟨hv',sv⟩ := min_norm tpos hv
    (le_mul_of_one_le_right (num tpos).le ((start_cases ht).1 rfl).2.2)
  refine ⟨_,_,_,?_,hz',sz,hv',sv,hq',sq⟩
  change (do
    guard (0 < max P.x.hi P.y.hi)
    guard (ordered (thirdQ P Z))
    guard (rayOK (thirdZ P (thirdQ P Z)) && rayOK (minNormI Q N₀))
    return (thirdZ P (thirdQ P Z),minNormI Q N₀,thirdQ P Z)) = _
  simp only [guard,hu,ok hq',ray_ok hz',ray_ok hv',Bool.and_self,↓reduceIte]
  rfl

