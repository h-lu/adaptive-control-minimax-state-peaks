module

public import PeakReview.Proofs.Rescale

/-! Expansion (8.9) on the true trajectory for every plant still feasible at the switch. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Augment

open Cap

variable {D : ℝ} {M : Plant n} {d : Vec n} {z u : ℕ → Vec n} {k i j : ℕ}

variable {N A : Plant n} {w : Noise n} {s t : ℕ} {x f : ℕ → Vec n}

theorem unscale (h : Large n D)
    (hs : s = t+n-1 ∨ s = t+n)
    (hl : Loop D (scalePlant D N) d (obs D N x t s) u) :
    let last := if s = t+n then x (t+n) else N *ᵥ x (t+n-1)
    |d ⬝ᵥ last - (-1:ℝ)^n * (border N (x (t+1)) d 0).det| ≤ err n * D^(n-1) := by
  intro last
  have hn := h.n2
  have hp := h.pos
  have h1 : obs D N x t s 0 = x (t+1) := by
    simp [obs,scaleAt,show t<s by omega]
  have h2 : obs D N x t s (n-1) = scaleAt D (n-1) last := by
    rw [obs,show t+(n-1)=t+n-1 by omega]
    rcases hs with h'|h'
    · simp [last,h',show t+n-1 ≠ t+n by omega]
    simp [last,h',show t+n-1 < t+n by omega,Nat.sub_add_cancel (show 1 ≤ t+n by omega)]
  have hc := scale_border h.n1 h.pos (scalePlant D N) (x (t+1)) d
  rw [scalePlant,smul_inv_smul₀ hp.ne'] at hc
  have hf := mul_le_mul_of_nonneg_right hl.final (pow_pos hp (n-1)).le
  rw [h1,h2,scaleAt,dotProduct_smul,smul_eq_mul,
    ←abs_of_pos (pow_pos hp (n-1)),←abs_mul,abs_of_pos (pow_pos hp (n-1))] at hf
  apply le_trans _ hf
  apply le_of_eq
  congr 1
  rw [hc,scalePlant,sub_mul,mul_right_comm (D^(n-1))⁻¹,inv_mul_cancel₀ (pow_pos hp _).ne']
  ring

theorem window_loop (h : Large n D) (hr : Track D (state (capped n D) A w 0) f)
    (hb : Big D (state (capped n D) A w 0) t) (hs : s = t+n-1 ∨ s = t+n)
    (ht : hit (state (capped n D) A w 0) s)
    (hf : fits (info D (capped n D) A w s) N) (hd : ‖d‖ ≤ D)
    (he : ∀ j < n, |d ⬝ᵥ state (capped n D) A w 0 (t+j)| ≤ 1) :
    Loop D (scalePlant D N) d (obs D N (state (capped n D) A w 0) t s)
      (act D (command (capped n D) A w) t s) := by
  refine ⟨h.n1,scaled_plant h.pos (info_prior hf),hd,
    fun _ hi => scale_past h.one (by omega) he hi,?_,?_⟩
  · intro i hi
    refine scale_pred h (fun _ hj => local_indices h hr hb (by omega) hj) ?_ hi
    intro hs'
    apply before_action
    rintro ⟨a,ha,hg⟩
    exact ht.2 a (ha.trans_lt hs') hg
  intro i hi
  exact scale_flow h.one (by omega) (fun _ hj => info_residual hf hj)

theorem expansion (h : Large n D) (hr : Track D (state (capped n D) A w 0) f)
    (hb : Big D (state (capped n D) A w 0) t) (hs : s = t+n-1 ∨ s = t+n)
    (ht : hit (state (capped n D) A w 0) s)
    (hf : fits (info D (capped n D) A w s) N) (hd : ‖d‖ ≤ D)
    (he : ∀ j < n, |d ⬝ᵥ state (capped n D) A w 0 (t+j)| ≤ 1) :
    let K := capped n D
    let x := state K A w 0
    let w₀ := x (t+1) - command K A w t - N *ᵥ x t
    let last := if s = t+n then x (t+n) else N *ᵥ x (t+n-1)
    ‖w₀‖ ≤ 1 ∧
      |d ⬝ᵥ last - (-1:ℝ)^n * (bordered N w₀ d (x t)).det| ≤ err n * D^(n-1) := by
  intro K x w₀ last
  have hn := h.n2
  refine ⟨info_residual hf (by omega : t<s),?_⟩
  unfold w₀
  rw [first_column,zero_action h hr hb,sub_zero]
  exact unscale h hs (window_loop h hr hb hs ht hf hd he)

end Augment

open Cap Augment in
theorem augmentedExpansion : Claim.augmentedExpansion := by
  intro n hn
  refine ⟨err n + 1,by linarith [err_nn n],?_⟩
  filter_upwards [eventually_large hn] with D h
  intro A w ha hw K x t hb s hs ht B hf d hd he w₀ last
  obtain ⟨f,hr,_⟩ := tracked h ha hw
  obtain ⟨hw₀,hb'⟩ := expansion h hr hb hs ht hf hd he
  exact ⟨hw₀,hb'.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_pos h.pos _).le)⟩

