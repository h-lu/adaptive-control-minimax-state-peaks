module
public import PeakReview.PlanarProof.ObservationValues

/-! The first length lies in [1,12], and the second in [2,26].
In the second domain the measured radius further restricts the latter. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Observation
open Mesh Mesh.Dual Mesh.E4
open Long (Bound scaled liftBound major gapBox)

theorem max_hi (C : Directions.Case) (sg : Bool) (j n : ℕ) (i : Fin 32) :
    (sheet C sg j n).hi i.val ≤ 5*scale := by
  dsimp only [sheet,high]
  split <;> simp only [Bool.cond_eq_ite,scale] <;> (try split_ifs) <;> decide

theorem shifted {x : ℝ} {p : Mix} (hv : eta p * oneNorm p.v = 1) (hp : 0 < eta p)
    (h : -oneNorm p.v ≤ x ∧ x ≤ oneNorm p.v) : Bound 0 65536 (eta p*x+1) := by
  norm_num [Bound,scale]
  constructor <;> linarith only [hv,mul_le_mul_of_nonneg_left h.1 hp.le,mul_le_mul_of_nonneg_left h.2 hp.le]

namespace Choice
variable {i : Fin 12} {p : Mix} {c : ℝ} {sg : Bool} (e : Choice i p c sg)
include e

theorem zBounds : Bound 2730 32768 (zeta p) := by
  have hz := e.zUnit
  norm_num [Bound,scale]
  constructor <;> linarith only [hz.sum,mul_le_mul_of_nonneg_left e.lengths.1 hz.pos.le,
    mul_le_mul_of_nonneg_left e.lengths.2.1 hz.pos.le]

theorem etaTop : eta p ≤ 1/2 := by
  linarith only [e.vUnit.sum,mul_le_mul_of_nonneg_left e.phys.vlen e.vUnit.pos.le]

theorem etaBounds :
    Bound 1260 (bif (situation i p).later then 7022 else 16384) (eta p) := by
  have hv := e.vUnit
  by_cases h : i.val/4 = 1
  · have hl := e.Rlong h
    norm_num [Bound,scale,situation,h]
    constructor <;> linarith only [hv.sum,mul_le_mul_of_nonneg_left e.lengths.2.2 hv.pos.le,hl,e.Rtop]
  norm_num [Bound,scale,situation,h]
  constructor <;> linarith only [hv.sum,mul_le_mul_of_nonneg_left e.lengths.2.2 hv.pos.le,e.etaTop]

theorem tBounds :
    Bound 0 (bif (situation i p).later then 5267 else 12288) (p.q*eta p) := by
  have hv := e.vUnit
  have ht := mul_le_mul_of_nonneg_right e.phys.q.2 hv.pos.le
  have hl := mul_le_mul_of_nonneg_right e.phys.q.1 hv.pos.le
  by_cases h : i.val/4 = 1
  · norm_num [Bound,scale,situation,h]
    constructor <;> linarith only [ht,hl,hv.pos,e.Rlong h,e.Rtop]
  norm_num [Bound,scale,situation,h]
  constructor <;> linarith only [ht,hl,hv.pos,e.etaTop]

theorem vBounds (j : Fin 2) (ht : |p.v j| ≤ 1+oneNorm p.z) :
    Bound 0 65536 (zeta p* |p.v j|) := by
  have hz := e.zUnit
  have he := e.zBounds.2
  norm_num [Bound,scale] at he ⊢
  constructor <;> linarith only [hz.sum,he,mul_nonneg hz.pos.le (abs_nonneg (p.v j)),
    mul_le_mul_of_nonneg_left ht hz.pos.le]

theorem Gcost : RealRay.SlabCost (rayV p) (rayZ p) (area i p) (eta p*p.G) 1 1 (zeta p*1) :=
  RealRay.zero_price (RealRay.zero_mem (by norm_num) (by norm_num) (by norm_num))
    e.zUnit e.vUnit e.phys.other

theorem Fcost : RealRay.SlabCost (rayV p) (rayZ p) (area i p) (eta p*p.F)
    (1-p.a/2) (1-p.b/2) (zeta p*(1-gainZ p/2)) :=
  RealRay.zero_price (RealRay.zero_mem (by linarith only [e.phys.a.2]) (by linarith only [e.phys.b.2])
    (by linarith only [e.phys.g])) e.zUnit e.vUnit e.phys.star

theorem fitAt (j : Fin 32) : Bound (low (situation i p) j.val)
    (high (situation i p) j.val) (vec i p c j.val) := by
  have hz := e.zUnit
  have hv := e.vUnit
  have hs {x : ℝ} := shifted (x := x) (p := p) hv.sum hv.pos
  have h₀ : Bound 0 0 0 := by norm_num [Bound]
  have hg : 0 ≤ gainZ p := abs_nonneg _
  have hr : 0 ≤ gainV p := abs_nonneg _
  have hr₀ := mul_nonneg hv.pos.le hr
  have hR : eta p*p.F ≤ eta p*radius p := by
    linarith only [hr₀,mul_le_mul_of_nonneg_left e.phys.first hv.pos.le]
  fin_cases j
  · change Bound 32768 32768 1;norm_num [Bound,scale]
  · exact major hz.lo hz.hi
  · exact major hv.lo hv.hi
  · exact h₀
  · exact Long.box e.phys.a.1 e.phys.a.2
  · exact Long.box e.phys.b.1 e.phys.b.2
  · change Bound 16384 24576 p.q
    norm_num [Bound,scale]
    constructor <;> linarith only [e.phys.q.1,e.phys.q.2]
  · exact liftBound (mul_nonneg hz.pos.le hg)
      (by linarith only [mul_le_mul_of_nonneg_left e.phys.g hz.pos.le] : zeta p*gainZ p ≤ zeta p) e.zBounds
  · exact liftBound hr₀ (by linarith only [mul_le_mul_of_nonneg_left e.phys.r hv.pos.le] :
      eta p*gainV p ≤ p.q*eta p) e.tBounds
  · exact h₀
  · exact Long.box (mul_nonneg hv.pos.le e.phys.fp) (hR.trans e.Rtop)
  · exact Long.box (mul_nonneg hv.pos.le e.phys.gp) (by linarith only [e.Gcost.price] : eta p*p.G ≤ 1)
  · exact liftBound (mul_nonneg hv.pos.le hg)
      (by linarith only [mul_le_mul_of_nonneg_left e.phys.g hv.pos.le] : eta p*gainZ p ≤ eta p) e.etaBounds
  · exact h₀
  · exact hs (sandwich (e.full e.magnitude) p.v le_rfl le_rfl)
  · exact hs (sandwich (opposite_of (e.full e.magnitude)) p.v le_rfl le_rfl)
  · exact hs (sandwich (e.reduced e.magnitude) p.v (sub_le_self _ e.phys.a.1) (sub_le_self _ e.phys.b.1))
  · exact Long.box ((mul_nonneg hv.pos.le e.phys.fp).trans hR) e.Rtop
  · exact e.zBounds
  · exact e.etaBounds
  · exact h₀
  · exact e.vBounds 0 e.top
  · exact e.vBounds 1 e.phys.right
  · exact h₀
  · exact h₀
  · exact gapBox (posBit i.val 0 == posBit i.val 1) hv.lo hv.hi hz.lo hz.hi
  · exact h₀
  · exact h₀
  · exact h₀
  · exact h₀
  · exact e.tBounds
  · exact h₀

theorem fits (j n : ℕ) : (sheet (situation i p) sg j n).Fits (vec i p c) :=
  fun k hk => e.fitAt ⟨k,hk⟩

end Choice
end StatePeaks.Proof.PlanarProof.Observation
