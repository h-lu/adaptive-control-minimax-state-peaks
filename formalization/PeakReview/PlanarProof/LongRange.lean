module

public import PeakReview.PlanarProof.LongInput

/-! Bounds from the length condition 2+2/q ≤ ‖v‖₁. We use the chord
over the actual interval for q to bound q² from above. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Long.Event
open Plane Plane.Terminal Mesh Mesh.Dual Mesh.Dual.Directions Mesh.Normal

variable {i : Fin 32} {p : Later} (e : Event i p)
include e

theorem Wmin {k : ℝ} (hk : 4*p.q ≤ k) : 2*k+8 ≤ k * oneNorm p.v := by
  have hp := div_nonneg (by norm_num : (0:ℝ) ≤ 2) e.H.qpos.le
  have hl : 0 ≤ oneNorm p.v-2 := by linarith only [e.limits.2,hp]
  linarith only [e.lenLow,mul_le_mul_of_nonneg_right hk hl]

theorem chord {l k : ℝ} (hl : l ≤ 4*p.q) (hk : 4*p.q ≤ k) :
    0 ≤ (k+l)*(4*p.q) - k*l - 32*(av p*p.q) - 32*(p.q*(av p*p.q)) := by
  have hv := e.vUnit
  have he := mul_le_mul_of_nonneg_left e.lenLow (mul_pos hv.pos e.H.qpos).le
  linarith only [he,congrArg (fun t => p.q^2*t) hv.sum,
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hk)]

theorem bounds {l k M : ℝ} (hl : l ≤ 4*p.q) (hk : 4*p.q ≤ k) (hm : ‖p.z‖ ≤ M) :
    0 ≤ k*(ax p*p.q) - 4*(p.q*(ax p*p.q)) ∧
    0 ≤ 4*(p.q*(ax p*p.q))-l*(ax p*p.q) ∧
    0 ≤ 4*(p.q*(ax p*p.q))-k*(ax p*p.q)-4*p.q+k*1 ∧
    0 ≤ l*(ax p*p.q)+4*p.q-l*1-4*(p.q*(ax p*p.q)) ∧
    0 ≤ M*az p-az p* |p.z 0| ∧ 0 ≤ M*az p-(1-az p* |p.z 0|) ∧
    0 ≤ k*(az p*oneNorm p.v)-(2*k+8)*az p ∧
    0 ≤ k*(az p* |p.v 0|+1)-(k+8)*az p ∧
    0 ≤ k*(az p* |p.v 1|+1)-(k+8)*az p ∧
    0 ≤ (k+l)*(4*p.q) - k*l*1 - 32*(av p*p.q) - 32*(p.q*(av p*p.q)) := by
  have hz := e.zUnit
  have hk₀ : 0 ≤ k := le_trans (by have := e.H.qpos; positivity) hk
  have hx := (mul_pos e.xUnit.pos e.H.qpos).le
  have hx' := sub_nonneg.mpr e.xHigh
  have hW := mul_le_mul_of_nonneg_left (e.Wmin hk) hz.pos.le
  rw [norm_max,max_le_iff] at hm
  repeat' apply And.intro
  · linarith only [mul_le_mul_of_nonneg_right hk hx]
  · linarith only [mul_le_mul_of_nonneg_right hl hx]
  · linarith only [mul_le_mul_of_nonneg_right hk hx']
  · linarith only [mul_le_mul_of_nonneg_right hl hx']
  · linarith only [mul_le_mul_of_nonneg_left hm.1 hz.pos.le]
  · have he := hz.sum
    rw [oneNorm] at he
    linarith only [he,mul_le_mul_of_nonneg_left hm.2 hz.pos.le]
  · linarith only [hW]
  · rw [oneNorm] at hW
    linarith only [hW,congrArg (fun l => k*l) hz.sum,
      mul_le_mul_of_nonneg_left (e.vTop 1) (mul_nonneg hk₀ hz.pos.le)]
  · rw [oneNorm] at hW
    linarith only [hW,congrArg (fun l => k*l) hz.sum,
      mul_le_mul_of_nonneg_left (e.vTop 0) (mul_nonneg hk₀ hz.pos.le)]
  simpa only [mul_one] using e.chord hl hk

theorem range_ok : Satisfies (vec p) (rangeRows (small i)) := by
  have hu := e.limits.1
  cases h₀ : small i <;> rw [h₀] at hu
  · have hh := e.bounds (l := 2) (k := 3) (by linarith [hu.1]) (by linarith [hu.2.1]) hu.2.2
    norm_num [rangeRows,okCons,okNil,q_sub,q_smul,Quad.val,l_sub,l_smul,W,Z,X,t,q,o,z,h,w₁,v₁,Directions.V,
      Lin.val,vec] at hh ⊢
    exact hh
  have hh := e.bounds (l := 1) (k := 2) (by linarith [hu.1]) (by linarith [hu.2.1]) hu.2.2
  norm_num [rangeRows,okCons,okNil,q_sub,q_smul,Quad.val,l_sub,l_smul,W,Z,X,t,q,o,z,h,w₁,v₁,Directions.V,
    Lin.val,vec] at hh ⊢
  exact hh

end StatePeaks.Proof.PlanarProof.Long.Event
