module

public import PeakReview.PlanarProof.LongRange

/-! Exact integer endpoints for the normalized length variables. All
rounding is outwards, including the bounds for the two successive ratios. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Long
open Plane Mesh Mesh.Dual

def qmin (u : Bool) : ℕ := bif u then 8192 else 16384
def qmax (u : Bool) : ℕ := bif u then 16384 else 24576
def vmin (u : Bool) : ℕ := bif u then 819 else 2730
def vmax (u : Bool) : ℕ := bif u then 2731 else 5267
def xmin (u : Bool) : ℕ := bif u then 390 else 1213
def wmin (u : Bool) : ℕ := bif u then 49152 else 76458
def wmax (u : Bool) : ℕ := bif u then 98304 else 114688
def lastMax (u : Bool) : ℕ := bif u then 70998 else 76069

structure Sizes (u : Bool) (p : Later) : Prop where
  q₀ : (qmin u : ℝ) ≤ 32768*p.q
  q₁ : 32768*p.q ≤ qmax u
  z₀ : (qmin u : ℝ) ≤ 32768*az p
  v₀ : (vmin u : ℝ) ≤ 32768*(av p*p.q)
  v₁ : 32768*(av p*p.q) ≤ vmax u
  x₀ : (xmin u : ℝ) ≤ 32768*(ax p*p.q)
  w₀ : (wmin u : ℝ) ≤ 32768*(az p*oneNorm p.v)
  w₁ : 32768*(az p*oneNorm p.v) ≤ wmax u
  last : 32768*(av p*oneNorm p.x) ≤ lastMax u

namespace Event
variable {i : Fin 32} {p : Later} (e : Event i p)
include e

theorem sizes_of {u : Bool} {l k M : ℝ} (hl : l ≤ 4*p.q) (hk : 4*p.q ≤ k) (hm : ‖p.z‖ ≤ M)
    (hu : (u=false ∧ l=2 ∧ k=3 ∧ M=1) ∨ (u=true ∧ l=1 ∧ k=2 ∧ M=2)) :
    Sizes u p := by
  rw [norm_max,max_le_iff] at hm
  have hz := e.zUnit
  have hv := e.vUnit
  have hx := e.xUnit
  have hzl : oneNorm p.z ≤ 2*M := by rw [oneNorm];linarith only [hm.1,hm.2]
  have hvl : oneNorm p.v ≤ 2+4*M := by linarith only [e.lenV,hzl]
  have hxl : oneNorm p.x ≤ k/2+4+8*M := by linarith only [e.lenX,hvl,hk]
  have h₁ := mul_le_mul_of_nonneg_left hzl hz.pos.le
  have h₂ := mul_le_mul_of_nonneg_left hvl hv.pos.le
  have h₃ := mul_le_mul_of_nonneg_left hxl hx.pos.le
  have h₄ := mul_le_mul_of_nonneg_left (e.Wmin hk) hv.pos.le
  have h₅ := mul_le_mul_of_nonneg_left (e.Wmin hk) hz.pos.le
  have h₆ := mul_le_mul_of_nonneg_left e.lenV hz.pos.le
  have h₇ := mul_le_mul_of_nonneg_left e.lenX hv.pos.le
  have h₈ := mul_le_mul_of_nonneg_left hl hv.pos.le
  have h₉ := mul_le_mul_of_nonneg_left hk hv.pos.le
  have h₁₀ := mul_le_mul_of_nonneg_left hl hx.pos.le
  rcases hu with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> constructor
  all_goals norm_num only [qmin,qmax,vmin,vmax,xmin,wmin,wmax,lastMax,
    Bool.cond_true,Bool.cond_false,Nat.cast_ofNat]
  all_goals linarith only [hl,hk,hz.sum,hv.sum,hx.sum,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,e.zHigh]

theorem sizes : Sizes (small i) p := by
  have hu := e.limits.1
  cases he : small i <;> rw [he] at hu
  · exact e.sizes_of (l := 2) (k := 3) (by linarith [hu.1]) (by linarith [hu.2.1])
      hu.2.2 (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
  exact e.sizes_of (l := 1) (k := 2) (by linarith [hu.1]) (by linarith [hu.2.1])
    hu.2.2 (Or.inr ⟨rfl,rfl,rfl,rfl⟩)

end Event
end StatePeaks.Proof.PlanarProof.Long
