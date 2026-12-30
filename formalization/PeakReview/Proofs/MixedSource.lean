module

public import PeakReview.Proofs.MixedRegion
public import PeakReview.Proofs.MeshCaps

/-! The exact real slice and both determinant bounds of the mixed test. -/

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

namespace Stage
variable {W : Stage}

structure Valid (W : Stage) (p : Mix) : Prop where
  domain : mixDomain W.d p
  hz : rayIn N₀ W.z p.z
  hv : rayIn N₀ W.v p.v
  ha : magIn N₀ W.a p.a
  hb : magIn N₀ W.b p.b
  ha' : W.a.hi ≤ N₀
  hb' : W.b.hi ≤ N₀
  hg : magIn N₀ W.g (gainZ p)
  hg' : W.g.hi ≤ N₀
  hr : magIn N₀ W.r (gainV p)
  hq : 0 ≤ W.q ∧ (W.q:ℝ) ≤ N₀*p.q

namespace Valid
variable (H : W.Valid p)
include H

theorem determinant : ordered W.raw = true ∧ Source true N₀ W.v W.z W.det p.v p.z := by
  have hh := det_cuts mpos (.inl rfl) H.hv H.hz H.ha H.hb H.hr.2.2 H.hg.2.2
  rw [Int.ediv_self mpos.ne'] at hh
  exact ⟨ok hh.1,mpos,H.hv,H.hz,hh.2,by simp⟩

theorem slice : (sliced p.z |p.v 0| (1-p.a) (1-p.b) (1-gainZ p)).Nonempty := by
  obtain ⟨ha,hb,_,hg,_,_,_,hv,_⟩ := H.domain
  apply exists_row (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hg) (abs_nonneg _)
  linarith only [hv]

theorem first : (sliced p.z |p.v 0| 1 1 1).Nonempty :=
  full_of H.domain.1.1 H.domain.2.1.1 (abs_nonneg _) H.slice

theorem second : (sliced p.z |p.v 1| 1 1 1).Nonempty := by
  obtain ⟨_,_,_,_,_,_,_,_,hw,_⟩ := H.domain
  apply exists_row zero_le_one zero_le_one zero_le_one (abs_nonneg _)
  simpa only [oneNorm,one_mul,add_assoc] using hw

theorem half_bias :
    0 ≤ W.bounds.pairSum ∧
    (N₀:ℝ)*halfBound p.v p.z |p.v 0| p.a p.b (gainZ p) ≤ W.bounds.half ∧
    (N₀:ℝ)*biasBound p.v p.z |p.v 0| p.a p.b (gainZ p) ≤ W.bounds.bias :=
  H.determinant.2.half_bias H.hv.2.1.2 H.domain.1 H.domain.2.1
    ⟨abs_nonneg _,H.domain.2.2.2.1⟩ H.ha.2.1 H.hb.2.1 H.hg.2.1 H.ha.1 H.hb.1 H.slice W.v.y

theorem center : (N₀:ℝ)*supportAt p.v p.z 0 1 1 1 ≤ W.G :=
  central_up mpos mpos H.hv H.hz H.determinant.2.det zero_le_one zero_le_one zero_le_one
    (mul_one _).le (mul_one _).le (mul_one _).le

theorem radius_hi : (N₀:ℝ)*radius p ≤ W.R := by
  exact min_up ((mul_le_mul_of_nonneg_left (rad_central H.first p.v)
    (num mpos).le).trans H.center) (H.determinant.2.radius H.hv.2.1.2 H.first)

theorem other_hi : (N₀:ℝ)*measuredRad p.v p.z |p.v 1| ≤ W.bounds.s :=
  H.determinant.2.radius H.hv.2.2.2 H.second

