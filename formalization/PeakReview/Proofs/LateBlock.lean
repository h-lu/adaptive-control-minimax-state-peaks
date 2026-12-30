module

public import PeakReview.Proofs.LastStrip

/-! A three-action block inside the thin parallelogram supplied by the last observation. -/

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

theorem qrange (hr : r.valid) : 0 < 1/r.D ∧ 1/r.D ≤ 3/4 :=
  ⟨one_div_pos.mpr (pos hr),(div_le_iff₀ (pos hr)).mpr (by linarith only [lower hr])⟩

theorem first_size (hr : r.valid) (hz : 3/(2-1/r.D) ≤ ‖r.Z k‖) :
    0 < ‖r.Z k‖ ∧ 1+3*r.D^2/‖r.Z k‖+3*r.D ≤ P r.D := by
  have hD := pos hr
  have hq : 0 < 2-1/r.D := by linarith only [(qrange hr).2]
  have hp := lt_of_lt_of_le (by positivity : 0 < (3:ℝ)/(2-1/r.D)) hz
  refine ⟨hp,?_⟩
  have hl : 3/‖r.Z k‖ ≤ 2-1/r.D := by
    rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ hq).mp hz
  have hh := mul_le_mul_of_nonneg_right hl (sq_nonneg r.D)
  rw [div_mul_eq_mul_div] at hh
  rw [P]
  have he : (1/r.D)*r.D^2 = r.D := by field_simp
  linarith only [hh,he]

theorem lateBlock : Claim.lateBlock := by
  intro r hr t j ht hu hz
  have hD := pos hr
  have hc : ∀ a ∈ Set.Icc j (j+2), (r.atTime a).phase = .centering :=
    fun a ha => hu.2 a (ht.trans ha.1) (Nat.lt_succ_of_le ha.2)
  have hh := archived hr (by omega : j+2 ≤ j+3) hc
  have hk : j ∈ Set.Icc j (j+2) := ⟨le_rfl,by omega⟩
  have hs : spanBound r.D (r.hull j (j+2)) :=
    span_enclosed (hh.true_row hk) (fun i => (hh.shapes hk i).1) (surround hr hk.2 hc)
  obtain ⟨hp,hq⟩ := first_size hr hz
  refine ⟨?_,hq⟩
  have he : ‖r.Z j‖ = r.D*‖r.x (j-1)‖ := by rw [Run.Z,norm_smul,Real.norm_eq_abs,abs_of_pos hD]
  rw [he] at hp
  have hx : 0 < ‖r.x (j-1)‖ := pos_of_mul_pos_right hp hD.le
  have hj := hu.1.1.trans_le ht
  obtain ⟨M,hM,hdet⟩ := Reflect.thin_box (y := r.x (j-1+1)-(r.atTime (j-1)).u) hD hs
    (fun i => (hh.shapes hk i).1) hx (fun i _ hf => earlier_strip hr hj hc i hf)
  have h := (Reflect.reflections _ hD _ _ _ (hh.block le_rfl le_rfl (plays hr)) hs).1 M hM
  change ‖r.x (j+3)‖ ≤ 1+3*|M.det|+3*r.D at h
  rw [hdet] at h
  rw [he,show 3*r.D^2/(r.D*‖r.x (j-1)‖)=3*(r.D/‖r.x (j-1)‖) by field_simp]
  exact h

