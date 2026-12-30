module

public import PeakReview.Proofs.Effective
public import PeakReview.Proofs.Leading
public import PeakReview.Proofs.Maximal

/-! The common algebraic limit and its general bounds, including dimension two. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem common_lb {c b : ℝ} (h : common n c)
    (hb : ∀ D : ℝ, 0 ≤ D → ENNReal.ofReal (b * D^n) ≤ gamma n D) :
    b ≤ c := by
  apply ge_of_tendsto h.2.1
  filter_upwards [eventually_gt_atTop (0:ℝ)] with D hD
  rw [le_div_iff₀ (pow_pos hD _)]
  exact (ENNReal.ofReal_le_iff_le_toReal (h.1 D hD.le).1).mp (hb D hD.le)

theorem common_ub (hn : 2 ≤ n) {c : ℝ} (h : common n c) :
    c ≤ H (n+1) / 2 := by
  obtain ⟨C,hC,he⟩ := leadingPolicy n hn
  have ht : Tendsto (fun D : ℝ => H (n+1) / 2 + C/D) atTop (𝓝 (H (n+1) / 2)) := by
    simpa using (tendsto_const_nhds (x := H (n+1)/2)).add (tendsto_id.const_div_atTop C)
  apply le_of_tendsto_of_tendsto h.2.1 ht
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with D hh hD
  have heq : (H (n+1)/2+C/D)*D^n = H (n+1)/2 * D^n + C*D^(n-1) := by
    rw [add_mul]
    congr 1
    rw [show n = n-1+1 by omega,pow_succ,Nat.add_sub_cancel]
    field_simp
  have hp := H_nonneg (n+1)
  rw [div_le_iff₀ (pow_pos hD _),heq]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((allValue_le_cost _).trans hh)

theorem fixed_leading (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : ℝ, common n c ∧ IsAlgebraic ℚ c ∧ (n : ℝ) ≤ c ∧ c ≤ H (n+1) / 2 := by
  obtain ⟨_,_,h⟩ := effectiveLimit
  obtain ⟨c,hc,ha,_⟩ := h n hn
  exact ⟨c,hc,ha,common_lb hc (fun _ hd => (power_lower hn hd).trans value_le_all),
    common_ub hn hc⟩

theorem common_two : common 2 2 := by
  obtain ⟨c,hc,_,hl,hu⟩ := fixed_leading 2 le_rfl
  norm_num [H_three] at hl hu
  rwa [show (2:ℝ) = c by linarith]

