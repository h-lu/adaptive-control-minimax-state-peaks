module

public import PeakReview.Proofs.TermPass

/-! Consequences of a strict later violation at the lower reciprocal radius. -/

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

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

theorem rho_pos (hl : tScale/4 ≤ l) : 0 < l*l/tScale := by
  have hv : 0 ≤ tScale/4 := by decide
  have he := mul_le_mul hl hl hv (hv.trans hl)
  have h : tScale ≤ l*l := (by decide : tScale ≤ tScale/4*(tScale/4)).trans he
  have ht := (outward (l*l) tScale tpos).2.1
  unfold tScale at *
  omega

theorem rho_upper (hn : 0 < N) (hl : 0 ≤ l) (hq : (l:ℝ) ≤ N*q) :
    ((l*l/N:ℤ):ℝ) ≤ N*q^2 := by
  apply floor hn
  rw [Int.cast_mul]
  have hl₀ := nonneg hl
  linarith only [mul_le_mul hq hq hl₀ (hl₀.trans hq)]

theorem strict (hn : 0 < N) (h : Data D H) (hv : ¬termGoal H)
    (hl : 0 ≤ l) (hq : (l:ℝ) ≤ N*H.q) (hf : (N:ℝ)*H.F ≤ m) (hg : (N:ℝ)*H.G ≤ g) :
    let ρ := l*l/N
    let C := 2*(l+ρ)*N
    (C:ℝ) ≤ N*H.a*(m+(ρ:ℝ)-3*N*H.s/2)+N*H.b*(g+(ρ:ℝ)) := by
  let ρ := l*l/N
  have h₀ := (num hn).le
  have he := mul_le_mul_of_nonneg_left (rho_upper hn hl hq)
    (mul_nonneg h₀ (show 0 ≤ 2-H.a-H.b by linarith [h.a1,h.b1]))
  have h₁ := mul_le_mul_of_nonneg_left hq h₀
  have h₂ := mul_le_mul_of_nonneg_left hf (mul_nonneg h₀ h.a)
  have h₃ := mul_le_mul_of_nonneg_left hg (mul_nonneg h₀ h.b)
  unfold termGoal at hv
  have h₄ := mul_le_mul_of_nonneg_left (not_le.mp hv).le (mul_nonneg h₀ h₀)
  intro ρ' C
  change ((2*(l+ρ)*N:ℤ):ℝ) ≤ _
  rw [Int.cast_mul,Int.cast_mul,Int.cast_add,Int.cast_ofNat]
  dsimp only [ρ,ρ'] at *
  linarith only [he,h₁,h₂,h₃,h₄]

theorem three_down (hr : (r:ℝ) ≤ N*s) : ((3*r/2:ℤ):ℝ) ≤ 3*N*s/2 := by
  apply floor (by decide)
  push_cast
  linarith only [hr]

theorem half_down (hr : (r:ℝ) ≤ N*s) : ((r/2:ℤ):ℝ) ≤ (N:ℝ)*s/2 := by
  apply floor (by decide)
  push_cast
  linarith only [hr]

theorem raised_pair {C f : ℤ} (ha : magIn N X a) (hb : magIn N Y b)
    (hl : 0 < l) (hv : (C:ℝ) ≤ N*a*f+N*b*l) :
    let U := if 0 < f then raiseI X ((C-Y.hi*l)/f) else X
    let V := raiseI Y ((C-U.hi*max 0 f)/l)
    magIn N U a ∧ sub X U ∧ magIn N V b ∧ sub Y V := by
  intro U V
  obtain ⟨hu,hs⟩ : magIn N U a ∧ sub X U := by
    unfold U
    split
    · next hp =>
      refine ⟨raise_mag ha (floor hp ?_),sub.raise _ _⟩
      rw [Int.cast_sub,Int.cast_mul]
      linarith only [hv,mul_le_mul_of_nonneg_right hb.2.2 (num hl).le]
    exact ⟨ha,sub.refl _⟩
  refine ⟨hu,hs,raise_mag hb (floor hl ?_),sub.raise _ _⟩
  rw [Int.cast_sub,Int.cast_mul,Int.cast_max,Int.cast_zero]
  have hh := mul_le_mul (le_max_right (0:ℝ) (f:ℝ)) hu.2.2 (mult0 ha) (le_max_left ..)
  linarith only [hv,hh]

