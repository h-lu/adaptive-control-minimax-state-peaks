module

public import PeakReview.Proofs.Fall

/-! Previous-strip bound for the decreasing branch, with the opposite-sign gain retained. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

theorem overhang {X K : ℝ} (ha : 0 < a) (hr : 0 < R) (hk : X ≤ K) :
    X*R/a-max 0 (X-a*s) ≤ R*s+max 0 (R/a-1)*max 0 (K-a*s) := by
  have hr' := div_pos hr ha
  have e : X*R/a = R*s+(R/a)*(X-a*s) := by field_simp;ring
  rw [e]
  have hm : (R/a-1)*max 0 (X-a*s) ≤ max 0 (R/a-1)*max 0 (K-a*s) := by
    exact mul_le_mul (le_max_right _ _) (max_le_max_left _ (sub_le_sub hk le_rfl))
      (le_max_left _ _) (le_max_left _ _)
  linarith only [hm,mul_le_mul_of_nonneg_left (le_max_right 0 (X-a*s)) hr'.le]

def reverseGain (p : Trial) :=
  if 1/2 ≤ p.a ∧ p.z p.i*p.z p.j*(p.D*p.pre p.j)*(p.D*p.pre p.i) < 0 then
    (2*p.a-1)*p.s else 0

theorem reverse_nonneg (p : Trial) : 0 ≤ reverseGain p := by
  unfold reverseGain
  split
  next h => exact mul_nonneg (by linarith [h.1]) (s0 p)
  exact le_rfl

theorem Data.prev_signed (h : Data p) (ha : 1/2 ≤ p.a) (hn : 0 < p.nMag) :
    p.U ≤ 1/p.D+(1+p.L-2*p.a*p.m+p.s)*p.v/(2*p.nMag)
      -max 0 (p.b*p.v-p.a*p.s)-reverseGain p := by
  let σ := outwardUnit (p.after p.i/p.D)
  have hσ : |σ| = 1 := outward_abs _
  have he := h.signed hn (.inl ha) hσ
  rw [Trial.U,show |p.after p.i|/p.D = σ*(p.after p.i/p.D) by
    unfold σ;rw [outward_mul,abs_div,abs_of_pos h.pos]]
  apply he.trans
  refine sub_le_sub ?_ le_rfl
  refine sub_le_sub ?_ le_rfl
  refine add_le_add le_rfl ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (v0 p)
  refine add_le_add le_rfl ?_
  apply mul_le_of_le_one_left (s0 p)
  apply (le_abs_self _).trans
  rw [abs_mul,hσ,one_mul]
  exact (outward_abs _).le

theorem Fall.older (h : Fall p q) (ha : 1/2 ≤ p.a) (hn : 0 < p.nMag) :
    p.W q+reverseGain p ≤ p.R q*p.s+p.v/(2*p.nMag)*(1+p.L-2*p.a*p.m+p.s)
          +max 0 (p.R q/p.a-1)*max 0 (p.e*p.v-p.a*p.s) := by
  have hh := overhang (s := p.s) h.apos h.ratio.1 (mul_le_mul_of_nonneg_right h.d.be h.vpos.le)
  have he := h.d.prev_signed ha hn
  rw [div_mul_eq_mul_div,mul_comm p.v (1+p.L-2*p.a*p.m+p.s)]
  unfold Trial.W
  linarith only [hh,he]

theorem slopeBounds : Claim.slopeBounds := by
  intro p hp
  have h := data hp
  refine ⟨h.rising,?_⟩
  intro hn q hq hq'
  have f : Fall p q := ⟨h,hn,hq,hq'⟩
  exact ⟨f.apos,f.vpos,f.excess,f.min_bound,f.safe,fun ha hb =>
    (le_add_of_nonneg_right (reverse_nonneg p)).trans (f.older ha hb)⟩

