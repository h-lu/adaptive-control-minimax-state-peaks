module

public import PeakReview.PlanarProof.LongSizes
public import PeakReview.PlanarProof.LongTogether

/-! Containment in the seed of every selected long-domain sheet. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Long
open Plane Mesh Mesh.Dual

def Bound (l u : ℕ) (x : ℝ) := (l:ℝ) ≤ scale*x ∧ scale*x ≤ (u:ℝ)

theorem box {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) : Bound 0 32768 x := by
  norm_num [Bound,scale]
  constructor <;> linarith

theorem major {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) :
    Bound (bif decide (1/2 ≤ x) then 16384 else 0)
      (bif decide (1/2 ≤ x) then 32768 else 16384) x := by
  by_cases h : 1/2 ≤ x <;> simp [Bound,scale,h,-one_div] <;> constructor <;> linarith

theorem scaled {l u : ℕ} {x : ℝ} (hl : (l:ℝ) ≤ 32768*x) (hu : 32768*x ≤ (u:ℝ)) :
    Bound l u x := by simpa only [Bound,scale,Nat.cast_ofNat] using And.intro hl hu

theorem liftBound {l u : ℕ} {x y : ℝ} (hl : 0 ≤ y) (h : y ≤ x) (hb : Bound l u x) :
    Bound 0 u y := by
  refine ⟨by simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) scale) hl,
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans hb.2⟩

theorem gapBox {x y : ℝ} (s : Bool) (hl : 0 ≤ x) (hu : x ≤ 1) (hl' : 0 ≤ y) (hu' : y ≤ 1) :
    Bound 0 32768 (Normal.gap s x y) :=
  let hh := RayRows.gap_bounds hl hu hl' hu' s
  box hh.1 hh.2.2.2

namespace Event
variable {i : Fin 32} {p : Later} (e : Event i p)
include e

theorem inputsV (j : Fin 2) :
    Bound 0 (bif small i then 49152 else 57344) (az p * |p.v j|) := by
  have hz := e.zUnit
  have hw := mul_le_mul_of_nonneg_left (e.vTop j) hz.pos.le
  have hh := e.sizes.q₁
  have he := e.zHigh
  refine ⟨by simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) scale) (mul_nonneg hz.pos.le (abs_nonneg _)),?_⟩
  cases h : small i <;> rw [h] at hh <;> norm_num [qmax,scale] at hh ⊢ <;>
    linarith only [hz.sum,hh,he,hw]

theorem inputsX (j : Fin 2) :
    Bound 0 (bif small i then 35499 else 38035) (av p * |p.x j|) := by
  have hv := e.vUnit
  have hw := mul_le_mul_of_nonneg_left (e.xTop j) hv.pos.le
  have hh := e.sizes.v₁
  refine ⟨by simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) scale) (mul_nonneg hv.pos.le (abs_nonneg _)),?_⟩
  cases h : small i <;> rw [h] at hh <;> norm_num [vmax,scale] at hh ⊢ <;>
    linarith only [hv.sum,hh,hw]

theorem fitAt (j : Fin 32) : Bound (low (small i) (situation i p) j.val)
    (high (small i) (situation i p) j.val) (vec p j.val) := by
  have hz := e.zUnit
  have hv := e.vUnit
  have hx := e.xUnit
  have hh := e.sizes
  have hq := scaled hh.q₀ hh.q₁
  have hZ := scaled hh.z₀ (show 32768*az p ≤ qmax (small i) by linarith only [hh.q₁,e.zHigh])
  have hV := scaled hh.v₀ hh.v₁
  have hX := mul_pos hx.pos e.H.qpos
  have ht := liftBound (mul_pos e.H.qpos hX).le
    (show p.q*(ax p*p.q) ≤ p.q by linarith only [mul_le_mul_of_nonneg_left e.xHigh e.H.qpos.le]) hq
  have hm (k : Fin 2) := liftBound (mul_nonneg hz.pos.le (e.zWidth k).1)
    (show az p*widthZ p k ≤ az p by linarith only [mul_le_mul_of_nonneg_left (e.zWidth k).2.1 hz.pos.le]) hZ
  have hH (k : Fin 2) := liftBound (mul_nonneg hv.pos.le (e.vWidth k).1)
    (mul_le_mul_of_nonneg_left (e.vWidth k).2.1 hv.pos.le) hV
  have hgap := gapBox (posBit i.val 1 == posBit i.val 2) hv.lo hv.hi hz.lo hz.hi
  rw [← hv.cross_eq hz] at hgap
  have hgap' := gapBox (posBit i.val 0 == posBit i.val 2) hx.lo hx.hi hz.lo hz.hi
  rw [← hx.cross_eq hz] at hgap'
  have hgap'' := gapBox (posBit i.val 0 == posBit i.val 1) hx.lo hx.hi hv.lo hv.hi
  rw [← hx.cross_eq hv] at hgap''
  have h0 : Bound 0 0 0 := by norm_num [Bound]
  fin_cases j
  · change Bound 32768 32768 1;norm_num [Bound,scale]
  · exact major hz.lo hz.hi
  · exact major hv.lo hv.hi
  · exact major hx.lo hx.hi
  · exact box e.H.a e.H.a1
  · exact box e.H.b e.H.b1
  · exact hq
  · exact liftBound (mul_nonneg hz.pos.le (abs_nonneg _))
      (by linarith only [mul_le_mul_of_nonneg_left e.H.g1 hz.pos.le] : az p*p.g ≤ az p) hZ
  · exact liftBound (mul_nonneg hv.pos.le (abs_nonneg _))
      (mul_le_mul_of_nonneg_left e.H.rq hv.pos.le) hV
  · apply box (mul_nonneg hx.pos.le (abs_nonneg _))
    change ax p*p.s ≤ 1
    linarith only [mul_le_mul_of_nonneg_left e.H.s hx.pos.le,
      mul_le_mul_of_nonneg_left e.xHigh e.H.qpos.le,e.H.qrange.2]
  · have he := e.costF.price
    apply box (mul_nonneg hx.pos.le (by unfold Later.F; positivity))
    change vec p 10 ≤ 1
    linarith only [he,mul_nonneg e.H.a hx.lo,mul_nonneg e.H.b (sub_nonneg.mpr hx.hi)]
  · apply box (mul_nonneg hx.pos.le (by unfold Later.G; positivity))
    change vec p 11 ≤ 1
    linarith only [e.costG.price]
  · exact hm 0
  · exact hm 1
  · exact hH 0
  · exact hH 1
  · exact h0
  · exact h0
  · exact hZ
  · exact hV
  · exact scaled (x := ax p*p.q) hh.x₀ (u := 32768) (by norm_num;linarith only [e.xHigh])
  · exact e.inputsV 0
  · exact e.inputsV 1
  · exact e.inputsX 0
  · exact e.inputsX 1
  · exact hgap
  · exact hgap'
  · exact hgap''
  · exact scaled hh.w₀ hh.w₁
  · exact scaled (x := av p*oneNorm p.x) (l := vmin (small i))
      (by linarith only [hh.v₀,mul_le_mul_of_nonneg_left e.qx hv.pos.le]) hh.last
  · exact ht
  · exact h0

theorem fits : (sheet (small i) (situation i p)).Fits (vec p) :=
  fun j hj => e.fitAt ⟨j,hj⟩

end Event
end StatePeaks.Proof.PlanarProof.Long
