module

public import PeakReview.Proofs.Stage

/-! One image choice with the exact telescoping factors from Lemma G.2. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

open MeasureTheory Set Real ProbabilityTheory Module
open scoped RealInnerProductSpace
namespace Completion

variable {m k r : ℕ}

def dimFactor (m : ℕ) := √(↑((m-1).factorial) : ℝ)

theorem factor_positive (m : ℕ) : 0 < dimFactor m :=
  sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos _)

theorem factor_step (hr : 1 ≤ r) : dimFactor (r+1) = √r * dimFactor r := by
  have h : r.factorial = r * (r-1).factorial := by
    cases r with
    | zero => omega
    | succ r => rw [Nat.add_sub_cancel,Nat.factorial_succ]
  rw [dimFactor,Nat.add_sub_cancel,h,Nat.cast_mul,sqrt_mul (Nat.cast_nonneg _),dimFactor]

def score (K : Policy n) (w : Noise n) (t : ℕ) (A : Op n n) (W : Frame n r) :=
  radius K w t A W * dimFactor r

def wt (p : ℕ) (x : ℝ) := x ^ (1/(p:ℝ))
def rate (c : ℝ) := c / √(exp 1)

variable {K : Policy n} {w : Noise n} {A : Op n n} {t p : ℕ}
    {W : Frame n (r+1)} {U : Frame n m} {d c : ℝ}

theorem score_pos {W : Frame n r} (h : Stage K w t A W) : 0 < score K w t A W :=
  mul_pos h.live (factor_positive r)

theorem rate_pos (hc : 0 < c) : 0 < rate c := by unfold rate;positivity

theorem move_bound {x z R R' : ℝ} (hc : 0 < c) (hr : 1 ≤ r) (hx : 0 < x) (hz : 0 < z)
    (hR : 0 < R)
    (h : c*R*(√((r:ℝ)/exp 1)*wt p (x/z)) ≤ R') :
    0 < R' ∧ rate c * (R * dimFactor (r+1) * wt p x) ≤ R' * dimFactor r * wt p z := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have h1 := factor_positive r
  have h2 : 0 < wt p z := Real.rpow_pos_of_pos hz _
  refine ⟨lt_of_lt_of_le (by unfold wt;positivity) h,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h h1.le) h2.le)
  rw [factor_step hr,rate,sqrt_div hr'.le,show wt p (x/z) = wt p x / wt p z from
    Real.div_rpow hx.le hz.le _]
  exact le_of_eq (by field_simp)

theorem image_step (h : Stage K w t A W) {F : Set (Euclid (m*(r+1)))}
    (hf : Eligible U W A d c F) (hc : 0 < c) (I : Frame m (r+1)) (hi : W = U.comp I)
    (hp : 0 < p) (he : Even p) (hl : p+2 ≤ r) :
    ∃ (A' : Op n n) (I' : Frame m r) (G : Set (Euclid (m*r))),
      Stage K w (t+1) A' (U.comp I') ∧ Eligible U (U.comp I') A' d c G ∧
      rate c * (score K w t A W * wt p ((normalLaw _).real F)) ≤
        score K w (t+1) A' (U.comp I') * wt p ((normalLaw _).real G) := by
  let R := radius K w t A W
  have hR : 0 < R := h.live
  obtain ⟨v,Y,hv,hy,hr,hzero⟩ := frame_cut (pull W (traj K w A t)) hR
  let J := I.comp Y
  let x := traj K w A (t+1)
  let b := (c*R)⁻¹ • pull U x
  obtain ⟨q,G,hg,hs⟩ := choose_image hf hv hy J b hp he hl
  let A' := A+c • shot (W v) (U q)
  have heq : W.comp Y = U.comp J := by rw [hi];rfl
  have heff : radius K w (t+1) A' (W.comp Y) = c*R * ‖pull J (q+b)‖ := by
    rw [radius,heq,show traj K w A' (t+1) = _ from h.effect hr (U q) c,pull_comp,
      LinearMap.comp_apply,map_add,map_smul,pull_apply]
    have e : pull U x + (c*R) • q = (c*R) • (q+b) := by
      rw [smul_add,smul_inv_smul₀ (mul_pos hc hR).ne' (pull U x),add_comm]
    change ‖pull J (pull U x + (c*R) • q)‖ = _
    rw [e,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hc hR)]
  have hb := move_bound (p := p) (r := r) hc (by omega) hf.2.1 hg.2.1 hR
    ((mul_le_mul_of_nonneg_left hs (mul_pos hc hR).le).trans_eq heff.symm)
  refine ⟨A',J,G,?_⟩
  rw [←heq]
  exact ⟨h.advance hzero (U q) c hb.1,hg,hb.2⟩


theorem group_steps (steps : ℕ) (hc : 0 < c) (hp : 0 < p) (he : Even p) (hl : p+2 ≤ k)
    {R : ℕ} {W : Frame n R} (h : Stage K w t A W)
    {F : Set (Euclid (m*R))} (hf : Eligible U W A d c F)
    (I : Frame m R) (hi : W = U.comp I) (hd : R = steps+k) :
    ∃ (B : Op n n) (Z : Frame n k),
      Stage K w (t+steps) B Z ∧ fits (prior n d) (mat B) ∧
      rate c ^ steps * (score K w t A W * wt p ((normalLaw _).real F)) ≤
        score K w (t+steps) B Z := by
  induction steps generalizing t R A with
  | zero =>
    rw [zero_add] at hd
    subst R
    obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero
      (show normalLaw _ F ≠ 0 by intro e;have := hf.2.1;simp [Measure.real_def,e] at this)
    obtain ⟨hs,hr⟩ := h.fill U c z
    refine ⟨_,W,hs,hf.2.2 z hz,?_⟩
    rw [Nat.add_zero,pow_zero,one_mul,score,score,hr]
    exact mul_le_of_le_one_right (score_pos h).le
      (Real.rpow_le_one measureReal_nonneg measureReal_le_one (by positivity))
  | succ steps ih =>
    cases R with
    | zero => omega
    | succ R =>
      obtain ⟨A',I',G,hs,hg,hb⟩ := image_step h hf hc I hi hp he (by omega)
      obtain ⟨B,Z,h1,h2,h3⟩ := ih hs hg I' rfl (by omega)
      rw [show t+(steps+1) = t+1+steps by omega]
      refine ⟨B,Z,h1,h2,?_⟩
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hb (pow_nonneg (rate_pos hc).le _)).trans h3

theorem group_gain {W : Frame n m} (h : Stage K w t A W)
    (steps : ℕ) (hd : m = steps+k) (hc : 0 < c) (hp : 0 < p) (he : Even p)
    (hl : p+2 ≤ k) (ha : fits (prior n (d-2*c)) (mat A)) :
    ∃ (B : Op n n) (Z : Frame n k), Stage K w (t+steps) B Z ∧ fits (prior n d) (mat B) ∧
      rate c ^ steps * (score K w t A W * exp (-((m:ℝ)^2)/(17*p))) ≤
        score K w (t+steps) B Z := by
  obtain ⟨F,hf,hlow⟩ := start_block W hc.le ha
  obtain ⟨B,Z,h1,h2,h3⟩ := group_steps steps hc hp he hl h hf LinearIsometry.id rfl hd
  refine ⟨B,Z,h1,h2,?_⟩
  apply le_trans _ h3
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (rate_pos hc).le _)
  apply mul_le_mul_of_nonneg_left _ (score_pos h).le
  rw [show -((m:ℝ)^2)/(17*p) = -((m:ℝ)^2)/17*(1/p) by ring,Real.exp_mul]
  exact Real.rpow_le_rpow (exp_pos _).le hlow (by positivity)

