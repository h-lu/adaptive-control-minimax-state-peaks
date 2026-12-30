module

public import PeakReview.Proofs.ToProbe
public import PeakReview.Proofs.ScalarClosed
public import PeakReview.Proofs.ThirdGain
public import PeakReview.Proofs.Translation

/-! Pre-switch bounds for the actual state and for any two retained rows. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Blocks

open Store

variable {r : Run} {v f : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool}

variable {lam : ℝ} {ε g : Point} {B : Probe} {H : Plant 2}

theorem wait_size (hD : 4/3 ≤ D) (hw : waitTest D z v) : oneNorm v ≤ 2+2*D := by
  rcases hw with h|h|h
  · have hq : 1/D ≤ 1 := (div_le_one (by linarith : 0 < D)).mpr (by linarith)
    linarith [Gain.sum_le v]
  · linarith
  exact h.2

theorem from_small (hr : r.valid) (hu : (r.atTime t).u = 0)
    (hc : oneNorm (r.x t) ≤ 2+2*r.D) : ‖r.x (t+1)‖ ≤ P r.D := by
  rw [trajectory,hu,add_zero,norm_iff (P_pos (pos hr).le).le]
  intro i
  have hc' : |r.A i ⬝ᵥ r.x t| ≤ r.D*oneNorm (r.x t) := Plane.box_dot (hr.2.1 i) 0 _
  change |r.A i ⬝ᵥ r.x t + r.w t i| ≤ _
  refine (abs_add_le ..).trans ?_
  unfold P
  linarith only [hc',mul_le_mul_of_nonneg_left hc (pos hr).le,
    (abs_coord _ i).trans (hr.2.2 t)]

theorem before_size (hr : r.valid) (hb : before r t) : ‖r.x (t+1)‖ ≤ P r.D := by
  obtain ⟨z,lam,h⟩ := raw_exists hr hb
  cases hl : r.large
  · obtain ⟨hw,rfl⟩ := h.wait hl
    exact from_small hr (by rw [h.cmd,mul_zero,zero_smul]) (wait_size (lower hr) hw)
  obtain ⟨hD,hz,hv,hn,rfl⟩ := h.delay hl
  let A : Plant 2 := fun i => normRow r.D (r.A i)
  have ha : fits (single z (r.x t)) A := fun i => h.rows i _ (both_true hr t i)
  have he : r.D • (A *ᵥ r.x t) = r.A *ᵥ r.x t := by
    ext i
    change r.D * (normRow r.D (r.A i) ⬝ᵥ r.x t) = _
    rw [←smul_eq_mul,←smul_dotProduct,undo (pos hr)]
    rfl
  have hh := (Gain.translated _ _ _ hD hz hv hn).2.2 A (r.w t) ha (hr.2.2 t)
  rw [smul_sub,he,smul_smul] at hh
  rw [trajectory,h.cmd,neg_mul,neg_smul,←sub_eq_add_neg]
  exact hh

theorem before_pair (hr : r.valid) (hb : before r t) (hf : both r t i f) (hg : both r t i g) :
    |(f-g) ⬝ᵥ r.x (t+1)|/2 ≤ P r.D-1 := by
  obtain ⟨_,B,w,lam,_,_,_,_,hd,hs,hw,_,hm,hl,he⟩ := scalar_pair hr hb hf hg
  rw [he]
  cases h : r.large
  · obtain ⟨ht,rfl⟩ := hm h
    have hD : 4/3 ≤ r.D ∧ r.D ≤ 2 := by simpa [h] using hr.1
    exact (Scalar.gains B r.D).1 hd hD.1 hD.2 ht hs w hw
  obtain ⟨ht,rfl⟩ := hl h
  exact ((Scalar.gains B r.D).2 ht).2 w hw

theorem before_radius {S : Set Point} (hr : r.valid) (hb : before r t)
    (hc : IsCompact S) (hn : S.Nonempty) (hs : ∀ p ∈ S, both r t i p) :
    rad (evals S (r.x (t+1))) ≤ P r.D-1 := by
  obtain ⟨m,d,hp,hm,he⟩ := (rad_greatest hn hc (r.x (t+1))).1
  have hh := before_pair hr hb (hs _ hp) (hs _ hm)
  rw [show m+d-(m-d) = (2:ℝ) • d by rw [two_smul];abel,smul_dotProduct,smul_eq_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  rw [he]
  linarith

theorem beforeSwitch : Claim.beforeSwitch := by
  intro r hr t m hb y E
  have ha : fits E r.A := fun i => ⟨retained hr t i,true_strip hr t i⟩
  exact ⟨before_size hr hb,ha,fun i => before_radius (i := i) hr hb
    (shape_update (shapes hr t i) _ _).1 ⟨_,ha i⟩ (fun _ h => both_update hb h)⟩

