module

public import PeakReview.Proofs.RoundedArea

/-! Enclosures for the three unsigned determinants of the surviving sample. -/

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


variable {R S p q a b r s : ℝ} {k j f l : ℤ} {pos : Bool}


theorem oriented_gap {f g : Bool} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |oriented g (p*(1-q)) - oriented f ((1-p)*q)| = gap (f == g) p q := by
  have hh := mul_nonneg hp (sub_nonneg.mpr hq')
  have hk := mul_nonneg (sub_nonneg.mpr hp') hq
  cases f <;> cases g <;> simp [oriented,gap]
  · rw [← abs_neg];congr 1;ring
  · rw [abs_of_nonneg (by linarith)];ring
  · rw [abs_of_nonpos (by linarith)];ring
  congr 1;ring

def measured (I : ZI) (R S d : ℝ) : Prop :=
  0 ≤ I.lo ∧ 0 ≤ I.hi ∧ Near I (M₀/(R*S)) d (1/4096)

theorem area_bounds (hp : View P R p) (hq : View Q S q) (hs : sub (crossI N₀ P Q) I)
    (ho : ordered I) : measured (absI I) R S (gap (P.pos == Q.pos) p q) := by
  have hr := hp.pos
  have ht := hq.pos
  have hw : 0 ≤ M₀/(R*S) := by positivity
  have h₁ := (near_product hp.large hq.large hp.x hq.y).signed Q.pos
  have h₂ := (near_product hp.large hq.large hp.y hq.x).signed P.pos
  have hv := ((h₁.sub h₂).cut hw hs).absolute hw
  rw [oriented_gap hp.p0 hp.p1 hq.p0 hq.p1] at hv
  exact ⟨le_max_left ..,absHi ho,hv.widen (by linarith)⟩

theorem tighten_sub {k j : ℤ} : sub I (tightenI 1 P Q A B k j I) :=
  ⟨le_max_left ..,min_le_left ..⟩

namespace Small
variable (h : Small i c t u)
include h

theorem measuredD : measured u.S.one.det (vlen c) (zlen c) (crossD i c) := by
  have hh := area_bounds h.viewV h.viewZ (I := u.S.vz) tighten_sub h.vz
  rw [h.vs.2.2,h.zs.2.2] at hh
  exact hh

theorem measuredE : measured u.two.det (xlen c) (zlen c) (crossE i c) := by
  have hh := area_bounds h.viewX h.viewZ (I := u.xz) tighten_sub h.xz
  rw [h.xs.2.2,h.zs.2.2] at hh
  exact hh

theorem measuredY : measured (absI u.xv) (xlen c) (vlen c) (crossY i c) := by
  have hh := area_bounds h.viewX h.viewV (I := u.xv) tighten_sub h.xv
  rw [h.xs.2.2,h.vs.2.2] at hh
  exact hh

