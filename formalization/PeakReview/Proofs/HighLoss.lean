module

public import PeakReview.Proofs.HighRange

/-! The four basic lower bounds on transverse support loss over a high-slope box. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

namespace High

variable {B : Box} {M N : ℚ}

theorem Region.z_bound (h : Region B p M N) : J p ≤ p.nMag+B.z M := by
  have hv : h₀ p*(g₀ p+B.u M) ≤ 1 := by
    rw [Box.u];push_cast
    exact (h.d.old_cost h.d.top (by norm_num : (3:ℝ)/4 ≤ 1) (by norm_num) le_rfl h.j_bound.2).2
  have hu : (0:ℝ) ≤ B.u M := by
    rw [Box.u];push_cast
    exact le_min (by norm_num) (div_nonneg (le_max_left _ _) (by norm_num))
  have he := product_loss (n0 p) h.mp.le hu h.d.past1.2.2.1 h.d.past1.2.2.2 hv
  have h₁ := min_le_min (mul_le_mul_of_nonneg_left h.j_bound.2 hu)
    (le_refl ((B.u M:ℝ)*M/(1+B.u M)))
  rw [J,Box.z];push_cast
  linarith only [he,h₁,mul_le_mul_of_nonneg_left h.hm (show 0 ≤ h₀ p from (h.d.prev01 _ _).1)]

theorem Live.product (h : Live B p) :
    min ((B.t:ℝ)*B.w) ((B.s:ℝ)*B.w/(1+B.w)) ≤ slack p := by
  have hv : p.H*(p.G+B.w) ≤ 1 := by
    rw [Box.w];push_cast
    have ht := h.d.prefix.cost (Nat.le_succ p.t) p.j h.d.top (by norm_num : (3:ℝ)/4 ≤ 1)
      (by norm_num) h.trange.1
    rw [show other p.j=p.i from twice p.i] at ht
    exact ht
  have hu : (0:ℝ) ≤ B.w := by
    rw [Box.w];push_cast
    exact le_min (by norm_num) (div_nonneg (le_max_left _ _) (by norm_num))
  have he := product_loss (v0 p) (s0 p) hu h.d.G01.2 h.d.H01.2 hv
  rw [mul_comm (B.t:ℝ),mul_comm (B.s:ℝ)]
  have h₁ := min_le_min (mul_le_mul_of_nonneg_left h.trange.1 hu)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.srange.1 hu)
      (show 0 ≤ 1+(B.w:ℝ) by linarith))
  linarith only [he,h₁,h.d.loss]

theorem Region.rate_cap' (h : Region B p M N) :
    (0:ℝ) ≤ B.rate M N ∧ (B.rate M N:ℝ)*p.m ≤ p.s ∧ (B.rate M N:ℝ)*p.nMag ≤ p.v := by
  rw [Box.rate];push_cast
  exact rate_cap h.mp h.np h.hm h.hn h.srange.1 h.trange.1 h.s0' h.t0

theorem Region.loss (h : Region B p M N) : (B.L₀ M N:ℝ) ≤ slack p := by
  obtain ⟨hl,hm,hn⟩ := h.rate_cap'
  rw [Box.L₀];push_cast
  exact max_le (max_le h.d.slack0 (by
    linarith only [h.d.weak_loss hl hm hn,mul_le_mul_of_nonneg_left h.trange.1 hl]))
    (max_le (h.d.higher_loss h.hm h.hn h.srange.1 h.trange.1 h.erange.1 h.s0' h.mp) h.product)

theorem Region.loss0 (_h : Region B p M N) : (0:ℝ) ≤ B.L₀ M N := by
  rw [Box.L₀];push_cast
  exact le_max_of_le_left (le_max_left _ _)


theorem Region.endpoint (h : Region B p M N) :
    (B.t:ℝ)-1-B.z M ≤ (1-2*p.G)*B.b M N := by
  have hi : (B.t:ℝ)-1-B.z M ≤ (1-2*p.G)*p.nMag := by
    linarith only [h.d.before.2.2.1,h.z_bound,h.trange.1]
  rw [Box.b]
  split
  next he =>
    have hv := real_lt he
    push_cast at hv
    have hp := pos_of_mul_pos_left (show 0 < (1-2*p.G)*p.nMag by linarith) (n0 p)
    exact hi.trans (mul_le_mul_of_nonneg_left h.hn hp.le)
  next he =>
    rcases le_total 0 (1-2*p.G) with hc|hc
    · have hv := real_le (le_of_not_gt he)
      push_cast at hv
      exact (show (B.t:ℝ)-1-B.z M ≤ 0 by linarith).trans (mul_nonneg hc h.j_bound.1)
    exact hi.trans (mul_le_mul_of_nonpos_left h.j_bound.2 hc)

theorem Region.loss_bounds (h : Region B p M N) : (0:ℝ) ≤ B.L M N ∧ (B.L M N:ℝ) ≤ slack p := by
  rw [Box.L]
  split
  next he =>
    have hp : (0:ℝ) < B.b M N := Rat.cast_pos.mpr he
    push_cast
    refine ⟨le_max_of_le_left h.loss0,max_le h.loss ?_⟩
    have hb : (1-p.G)*(B.t:ℝ) ≤ slack p := by
      linarith only [h.d.loss,mul_le_mul_of_nonneg_left h.trange.1 (sub_nonneg.mpr h.d.G01.2),
        mul_nonneg (sub_nonneg.mpr h.d.H01.2) (s0 p)]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*B.b M N)]
    linarith only [mul_le_mul_of_nonneg_left h.endpoint h.t0,mul_le_mul_of_nonneg_right hb hp.le]
  exact ⟨h.loss0,h.loss⟩

