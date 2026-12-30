module

public import PeakReview.Proofs.MajorAxes

/-! Entry inequalities after replacing a clipped maximum by the original one. At most 83 numerator units are lost in a Z coordinate and at most 20 in the parameter. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


variable {R S p q a b r s : ℝ} {k j f l : ℤ} {pos : Bool}


namespace Small
variable (h : Small i c t u)
include h

theorem firstRegion (hd : i.val/8 = 1) :
    (u.S.q.lo:ℝ)*mZ c ≤ M₀*M₀ + 84*M₀ ∧ 2*M₀ ≤ vlen c ∧
    (u.S.q.lo:ℝ) ≤ 2*(mV c-M₀) := by
  obtain ⟨_,hz,hv,hq⟩ := h.one hd
  have h₀ : 0 < u.S.q.lo := lt_of_lt_of_le (by decide) h.qrange.1
  have hu := (outward (N₀*N₀) u.S.q.lo h₀).2.2.1
  have he : max (c 0).hi (c 1).hi - 84 ≤ roundUp (N₀*N₀) u.S.q.lo-1 := by
    have := h.zmax;omega
  have h₁ := (mul_le_mul_of_nonneg_right he h₀.le).trans hu.le
  have h₂ : u.S.q.lo ≤ N₀ := by have := h.qrange;unfold tScale at *;omega
  have h₃ : u.S.q.lo * max (c 0).hi (c 1).hi ≤ N₀*N₀ + 84*N₀ := by linarith only [h₁,h₂]
  unfold mZ mV vlen
  exact ⟨by exact_mod_cast h₃,by exact_mod_cast hv,by exact_mod_cast hq⟩

theorem nextRegion (hd : i.val/8 = 2) :
    M₀*M₀ ≤ (u.S.q.lo:ℝ)*mZ c + zlen c ∧
    (2*M₀-u.S.q.lo)*mZ c ≤ 3*M₀*M₀ + 168*M₀ + 20*zlen c := by
  obtain ⟨hp,hl,hu,_⟩ := h.two hd
  have h₁ := (outward (N₀*N₀) _ hp).2.1
  have h₂ := mul_le_mul_of_nonneg_right (add_le_add_left hl 1) hp.le
  have h₃ : N₀*N₀ ≤ (u.S.q.lo+1) * max (c 0).hi (c 1).hi := by linarith only [h₁,h₂]
  have hh : 0 < 2*N₀-u.S.q.hi := by have := h.qrange;unfold tScale at *;omega
  have hz := (outward (3*N₀*N₀) _ hh).2.2.1
  have ht : max (c 0).hi (c 1).hi - 84 ≤ roundUp (3*N₀*N₀) (2*N₀-u.S.q.hi)-1 := by
    have := h.zmax;omega
  have h₄ := (mul_le_mul_of_nonneg_right ht hh.le).trans hz.le
  have h₅ : 0 ≤ u.S.q.hi := by have := h.qrange;unfold tScale at *;omega
  have h₆ := mul_le_mul_of_nonneg_right h.qgap hp.le
  have h₇ : (2*N₀-u.S.q.lo)*max (c 0).hi (c 1).hi ≤
      3*N₀*N₀ + 168*N₀ + 20*max (c 0).hi (c 1).hi := by linarith only [h₄,h₅,h₆]
  have h₈ : M₀*M₀ ≤ (u.S.q.lo+1 : ℝ) * mZ c := by unfold mZ;exact_mod_cast h₃
  have h₉ : (2*M₀-u.S.q.lo)*mZ c ≤ 3*M₀*M₀ + 168*M₀ + 20*mZ c := by
    unfold mZ;exact_mod_cast h₇
  constructor <;> linarith only [h₈,h₉,h.mZle]

theorem gap_z (hd : i.val/8 = 2) : 1024*M₀ ≤ 769*zlen c := by
  have hu := mul_le_mul_of_nonneg_right h.qle ((by norm_num : (0:ℝ) ≤ M₀).trans h.minZ)
  linarith only [hu,h.mZle,(h.nextRegion hd).1]

theorem first_sum (hd : i.val/8 = 1) :
    2*M₀+u.S.q.lo ≤ 2*mV c ∧ 16*(u.S.q.lo:ℝ) ≤ 9*mV c ∧
      (u.S.q.lo:ℝ)*(2*M₀+u.S.q.lo) ≤ u.S.q.lo*(2*mV c) := by
  have hh := (h.firstRegion hd).2.2
  have he : 2*M₀+u.S.q.lo ≤ 2*mV c := by linarith
  exact ⟨he,by linarith only [he,h.qle],mul_le_mul_of_nonneg_left he
    (by linarith only [h.qlo])⟩

