module

public import PeakReview.Proofs.TermData

/-! Bounds at the preceding centered observation and the two actual terminal deviations. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p : Point} {i j : Fin 2} {K : Policy 2}

namespace Terminal

open Cuts

variable {h : Later} {d : ℕ} {I : Family} {q g e m w σ : ℝ} {L f v δ : Point} {S : Set Point} {F : Rows 2}

theorem sep_abs (hσ : |σ| = 1) (p f : Point) (i) :
    |sep σ p f i| = |p i-f i|/2 := by
  rw [sep,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,abs_mul,abs_div,hσ,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem sep_coord (hσ : |σ|=1) (hp : p ∈ box 2 1) (hf : f ∈ box 2 1) (i) :
    |sep σ p f i| ≤ 1 := by
  rw [sep_abs hσ]
  linarith only [hp i,hf i,abs_sub (p i) (f i)]

theorem sep_center (hσ : |σ|=1) (hp : |p i|+|δ i| ≤ 1) (hf : f ∈ box 2 1) :
    |sep σ p f i| ≤ 1-|δ i|/2 := by
  rw [sep_abs hσ]
  linarith only [hp,hf i,abs_sub (p i) (f i)]

theorem radius_cap (hf : good 1 F) (x : Point) (i) : rad (evals (F i) x) ≤ oneNorm x := by
  obtain ⟨p,d,hp,hm,he⟩ := (rad_greatest (hf i).1 (hf i).2.1 x).1
  have hn (j) : |d j| ≤ 1 :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans
      (pair_cap (show pairIn (F i) p d from ⟨hp,hm⟩) (hf i).2.2.2 j)
  rw [he]
  simpa only [one_mul,oneNorm] using Slab.box_bound (hn 0) (hn 1) x

theorem Data.v0 (H : Data d h) :
    |h.v 0| ≤ 1+(1-h.a/2)*|h.z 0|+(1-h.b/2)*|h.z 1|-3*h.g/2 := by
  obtain ⟨f,hf,_,he,_⟩ := separation H.start H.cut1
  have he₀ := sep_center (show |sign (h.v 0)| = 1 from outward_abs _)
    (H.dir_bound 0) ((H.start _).2.2.2 hf)
  have he₁ := sep_center (show |sign (h.v 0)| = 1 from outward_abs _)
    (H.dir_bound 1) ((H.start _).2.2.2 hf)
  rw [Later.dir,Slab.dir_first H.a] at he₀
  rw [Later.dir,Slab.dir_other _ H.b] at he₁
  have hs := (le_abs_self _).trans (Slab.box_bound he₀ he₁ h.z)
  unfold Later.g
  linarith only [he,hs]

theorem Data.v1 (H : Data d h) : |h.v 1| ≤ 1+oneNorm h.z :=
  (cut_magnitude (H.first _ H.single_l)).trans
    (add_le_add le_rfl ((mid_bound (H.start 1).2.1 (H.start_sub _ H.single_l) _).trans
      (radius_cap H.start h.z _)))

theorem laterBounds : Claim.laterBounds := by
  intro d h ht
  have H := data ht
  refine ⟨H.a1,H.b1,H.g1,H.rq,H.fs,H.v0,H.v1,?_,H.f_bound,H.g_bound⟩
  intro hd
  linarith only [Slab.response (H.single_tight hd)]

theorem terminalUse : Claim.terminalUse := by
  intro d h y ht hy hg
  have H := data ht
  have hp := H.qpos
  have hh := projected hy.1 hy.2 H.a H.b
  change |h.dir ⬝ᵥ (h.q^2 • y)| ≤
    h.a*(|dev h.next 0 h.p h.x|-h.s)+h.b*|dev h.next 1 h.l h.x|+(h.a+h.b)*h.q^2 at hh
  have hu : |h.dir ⬝ᵥ (h.q^2 • y)| ≤ h.q*(2+2*h.q) := by
    unfold termGoal at hg
    linarith only [hg,hh,mul_le_mul_of_nonneg_left H.f_bound H.a,
      mul_le_mul_of_nonneg_left H.g_bound H.b]
  apply physical_peak (one_div_pos.mpr hp)
  rw [one_div_one_div,one_div,inv_inv]
  apply le_of_mul_le_mul_left _ hp
  rw [sq,mul_smul,dotProduct_smul,smul_eq_mul,abs_mul,abs_of_pos hp] at hu
  exact hu

