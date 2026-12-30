module

public import PeakReview.Proofs.Measured

/-! The mixed main comparison first substitutes the true reciprocal radius. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

theorem mpos : 0 < mScale := by decide
theorem tpos : 0 < tScale := by decide

theorem room (_hn : 0 < N) (ha : X.hi ≤ N) (hb : Y.hi ≤ N) :
    0 ≤ 2*(N:ℝ)-X.hi-Y.hi := by
  exact_mod_cast (show 0 ≤ 2*N-X.hi-Y.hi by omega)

theorem mix_main {F G : ℝ} {f h : ℤ} (hn : 0 < N)
    (ha : magIn N X a) (hb : magIn N Y b) (hx : X.hi ≤ N) (hy : Y.hi ≤ N)
    (hs : s ≤ q) (hf₀ : 0 ≤ F) (hg₀ : 0 ≤ G) (hq₀ : 0 ≤ q)
    (hf : (N:ℝ)*F ≤ f) (hg : (N:ℝ)*G ≤ h) (hr : (r:ℝ) ≤ N*s) (hq : (l:ℝ) ≤ N*q)
    (hp : X.hi*(f-r)+Y.hi*h ≤ 2*N*N+l*(2*N-X.hi-Y.hi)) :
    a*(F-s)+b*G ≤ 2+(2-a-b)*q := by
  have hn₀ := num hn
  have h₁ := mul_le_mul_of_nonneg_right ha.2.2
    (mul_nonneg hn₀.le (show 0 ≤ F-s+q by linarith only [hs,hf₀]))
  have h₂ := mul_le_mul_of_nonneg_right hb.2.2 (mul_nonneg hn₀.le (add_nonneg hg₀ hq₀))
  have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub hf hr) (hi0 ha)
  have h₄ := mul_le_mul_of_nonneg_left hg (hi0 hb)
  have h₅ := mul_le_mul_of_nonneg_right hq (room hn hx hy)
  have h₆ := Int.cast_le (R := ℝ) |>.mpr hp
  push_cast at h₆
  apply le_of_mul_le_mul_left _ (mul_pos hn₀ hn₀)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem axial_extra (hn : 0 < N) (hb : magIn N Y b) (hy : Y.hi ≤ N)
    (hg : magIn N Z s) (hl : 0 < Y.lo) :
    (N:ℝ)*(2*(1-b)+2*(1-b)*s/b) ≤
      (roundUp (2*(N-Y.lo)*(Y.lo+Z.hi)) Y.lo : ℝ) := by
  have hn₀ := num hn
  have hb₀ := pos_of_mul_pos_right ((num hl).trans_le hb.2.1) hn₀.le
  apply ceil hl
  push_cast
  have h₀ := value0 hn hg
  have hv := sub_nonneg.mpr (value1 hn hb.2 hy)
  have hw : (Y.lo:ℝ)*s/b ≤ Z.hi := by
    rw [div_le_iff₀ hb₀]
    linarith only [mul_le_mul_of_nonneg_right hb.2.1 h₀,mul_le_mul_of_nonneg_right hg.2.2 hb₀.le]
  calc
    _ = 2*(N-N*b)*(Y.lo+(Y.lo:ℝ)*s/b) := by field_simp
    _ ≤ _ := by
      have hh := mul_nonneg hn₀.le hv
      have hl₀ := num hl
      refine mul_le_mul (by gcongr;exact hb.2.1) (by gcongr) (by positivity) ?_
      linarith only [hh,hb.2.1]

