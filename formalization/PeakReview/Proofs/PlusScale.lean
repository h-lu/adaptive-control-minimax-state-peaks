module

public import PeakReview.Proofs.PositiveCorners

/-! The two unit parameters for the diagonal entries and the denominator-cleared objective. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plus

open Scalar Scalar.Pair

variable {d : Pair} {l a b r w y z : ℝ} {k : PlusKey}

def diag (d : Pair) := (d.h-d.E)/(d.b-d.a)
def frac (d : Pair) := (1-d.f)/(d.h-d.E)

theorem diag_mem (H : d.Concern l) : diag d ∈ Set.Icc (0 : ℝ) 1 := by
  have hh := sub_pos.mpr H.hot.lt
  refine ⟨div_nonneg (sub_nonneg.mpr H.hot.hlo.le) hh.le,(div_le_one hh).mpr ?_⟩
  unfold E;linarith [(abs_le.mp H.h).2]

theorem frac_mem (H : d.Concern l) : frac d ∈ Set.Icc (0 : ℝ) 1 := by
  have hh := sub_pos.mpr H.hot.hlo
  refine ⟨div_nonneg (sub_nonneg.mpr (abs_le.mp H.f).2) hh.le,(div_le_one hh).mpr ?_⟩
  have he := H.excess;unfold τ c at he;unfold E;linarith

theorem h_diag (H : d.Concern l) : (d.b-d.a)*diag d = d.h-(1-d.b) :=
  mul_div_cancel₀ _ (sub_pos.mpr H.hot.lt).ne'

theorem f_diag (H : d.Concern l) : (d.b-d.a)*(diag d*frac d) = 1-d.f := by
  rw [←mul_assoc,h_diag H]
  exact mul_div_cancel₀ _ (sub_pos.mpr H.hot.hlo).ne'

theorem rate_diag (H : d.Concern l) : diag d-diag d*frac d = rate d := by
  unfold rate
  rw [eq_div_iff (sub_pos.mpr H.hot.lt).ne']
  unfold τ c
  linarith [h_diag H,f_diag H]

def poly (A t b H R e m r u w : ℝ) :=
  let a := b*A
  let F := H*R
  let h := (1-b)*t+(b*t-a)*H
  let f := t-(b*t-a)*F
  let P := e*t*t-A*((2-b)*t-h)
  let Q := (2-b)*t-f-A*m
  let B := b*(P+A*Q)
  2*t*t*t-(H-F)*w*B-b*Q*t*t-(P*m-Q*f)*r-b*e*P*(t-u)

theorem poly_eq (H : d.Concern l) (e m r w t : ℝ) :
    poly (t*d.A) t d.b (diag d) (frac d) e m (t*r) (t*|r|) (t*w) =
      t^3*(2-payoff d r w e e m) := by
  have hh : (1-d.b)*t+(d.b*t-d.b*(t*d.A))*diag d = t*d.h := by
    rw [mul_left_comm d.b t d.A,mul_comm d.b d.A,H.hot.Ab]
    linear_combination t*h_diag H
  have hf : t-(d.b*t-d.b*(t*d.A))*(diag d*frac d) = t*d.f := by
    rw [mul_left_comm d.b t d.A,mul_comm d.b d.A,H.hot.Ab]
    linear_combination -t*f_diag H
  dsimp only [poly]
  rw [hh,hf,rate_diag H]
  unfold payoff c
  ring

