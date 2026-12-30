module

public import PeakReview.Proofs.MixedPlan

/-! Geometric and radius consequences of each mixed region. -/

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

variable {p : Mix} {D : ℕ} {i : Fin 12} {c₀ : Cell 6}

namespace E4

local notation "N₀" => mScale

def gainZ (p : Mix) := |planePair p.a p.b ⬝ᵥ p.z|
def gainV (p : Mix) := |planePair p.a p.b ⬝ᵥ p.v|
def radius (p : Mix) := measuredRad p.v p.z |p.v 0|

theorem regions (hp : mixDomain D p) :
    (D ≠ 2 → 1 ≤ ‖p.z‖ ∧ 5/4 ≤ ‖p.v‖ ∧ 2 ≤ oneNorm p.v) ∧
    (D = 2 → 2+2/p.q ≤ oneNorm p.v) ∧
    (D = 1 → 2+2/p.q ≤ radius p) ∧
    (D = 0 → p.F ≤ biasBound p.v p.z |p.v 0| p.a p.b (gainZ p)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hr⟩ := hp
  rcases hr with ⟨rfl,hl,hb⟩|⟨rfl,hl,ht⟩|⟨rfl,_,ht⟩
  · exact ⟨fun _ => ⟨hl.1,hl.2.2⟩,by simp,by simp,fun _ => hb⟩
  · exact ⟨fun _ => ⟨hl.1,hl.2.2⟩,by simp,fun _ => ht,by simp⟩
  exact ⟨by simp,fun _ => ht,by simp,by simp⟩

theorem large_sum (hp : mixDomain D p) (ht : 2+2/p.q ≤ a) : 14/3 ≤ a := by
  have he := hp.2.2.1
  have hq : 0 < p.q := by linarith [he.1]
  have hu : 8/3 ≤ 2/p.q := (le_div_iff₀ hq).mpr (by linarith [he.2])
  linarith only [hu,ht]

theorem gainZ_hi (hp : mixDomain D p) : (N₀:ℝ)*gainZ p ≤ N₀ :=
  mul_le_of_le_one_right (num mpos).le hp.2.2.2.1

theorem gainV_hi (hp : mixDomain D p) : (N₀:ℝ)*gainV p ≤ ((3*N₀/4:ℤ):ℝ) := by
  have hr : gainV p ≤ 3/4 := hp.2.2.2.2.1.trans hp.2.2.1.2
  norm_num [mScale];linarith only [hr]

theorem start_bounds (hp : mixDomain D p) (hz : rayIn N₀ P p.z) (hv : rayIn N₀ Q p.v) :
    rayIn N₀ (zStart D P) p.z ∧ raySub P (zStart D P) ∧
    rayIn N₀ (vStart D Q) p.v ∧ raySub Q (vStart D Q) := by
  unfold zStart vStart
  split
  · next hd =>
    refine ⟨hz,raySub.refl _,min_sum hv ?_⟩
    have hl := large_sum hp ((regions hp).2.1 hd)
    norm_num [mScale,oneNorm] at hl ⊢
    linarith only [hl]
  next hd =>
    obtain ⟨hh,h₁,h₂⟩ := (regions hp).1 hd
    have he := min_norm mpos hz (le_mul_of_one_le_right (num mpos).le hh)
    have hx := min_norm mpos hv (k := 5*N₀/4) (by norm_num [mScale];linarith only [h₁])
    have hy := min_sum hx.1 (k := 2*N₀) (by norm_num [mScale];linarith only [h₂])
    exact ⟨he.1,he.2,hy.1,hx.2.trans hy.2⟩

theorem start_q (hp : mixDomain D p) (hv : rayIn N₀ Q p.v) :
    0 ≤ qStart D Q ∧ (qStart D Q:ℝ) ≤ N₀*p.q := by
  have hl : 0 ≤ N₀/2 := by decide
  have hq := hp.2.2.1.1
  have hh : ((N₀/2:ℤ):ℝ) ≤ N₀*p.q := by norm_num [mScale];linarith only [hq]
  unfold qStart
  split
  · next hd =>
    rw [Int.cast_max]
    exact ⟨hl.trans (le_max_left ..),max_le hh
      (length_low (by linarith only [hq]) ((regions hp).2.1 hd) (sum_hi hv) mpos)⟩
  exact ⟨hl,hh⟩

