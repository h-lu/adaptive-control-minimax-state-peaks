module

public import PeakReview.Proofs.Strict

/-! The strengthened coefficients and upper cut on the third projection. -/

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

theorem strict_top {C : ℤ} (ha : magIn N X a) (hb : magIn N Y b)
    (hf : 0 ≤ (m:ℝ)) (hg : 0 ≤ (g:ℝ)) (hs : 0 ≤ (N:ℝ)*s) (hu : (N:ℝ)*s ≤ u)
    (hv : (C:ℝ) ≤ N*a*(m-3*N*s/2)+N*b*g) :
    (N:ℝ)*s ≤ ((if 0 < X.lo then min u
      (roundUp (2*(X.hi*m+Y.hi*g-C)) (3*X.lo)) else u : ℤ):ℝ) := by
  split
  · next hp =>
    rw [Int.cast_min]
    refine le_min hu (ceil (mul_pos (by decide : (0:ℤ) < 3) hp) ?_)
    push_cast
    linarith only [hv,mul_le_mul_of_nonneg_right ha.2.1 hs,
      mul_le_mul_of_nonneg_right ha.2.2 hf,mul_le_mul_of_nonneg_right hb.2.2 hg]
  exact hu

theorem back_bounds (hn : N = tScale) (h : Data D H) (hv : ¬termGoal H)
    (ha : magIn N X H.a) (hb : magIn N Y H.b)
    (hl : N/4 ≤ l) (hq : (l:ℝ) ≤ N*H.q) (hf : (N:ℝ)*H.F ≤ m) (hg : (N:ℝ)*H.G ≤ g)
    (hs : (r:ℝ) ≤ N*H.s) (hu : (N:ℝ)*H.s ≤ u) :
    let ρ := l*l/N
    let C := 2*(l+ρ)*N
    let f := m+ρ-3*r/2
    let k := g+ρ
    let U := if 0 < f then raiseI X ((C-Y.hi*k)/f) else X
    let V := raiseI Y ((C-U.hi*max 0 f)/k)
    let top := if 0 < U.lo then min u
      (roundUp (2*(U.hi*(m+ρ)+V.hi*k-C)) (3*U.lo)) else u
    magIn N U H.a ∧ sub X U ∧ magIn N V H.b ∧ sub Y V ∧ 0 ≤ top ∧ (N:ℝ)*H.s ≤ top := by
  subst N
  intro ρ C f k U V top
  have hn₀ := (num tpos).le
  have hk₀ : 0 ≤ (g:ℝ) := (mul_nonneg hn₀ (G_nonneg H)).trans hg
  have hf₀ : 0 ≤ (m:ℝ) := (mul_nonneg hn₀ (F_nonneg H)).trans hf
  have hp : 0 < k := add_pos_of_nonneg_of_pos (by exact_mod_cast hk₀) (rho_pos hl)
  have ht : (C:ℝ) ≤ tScale*H.a*(m+(ρ:ℝ)-3*tScale*H.s/2)+tScale*H.b*(g+(ρ:ℝ)) :=
    strict tpos h hv ((by decide : 0 ≤ tScale/4).trans hl) hq hf hg
  have he : (C:ℝ) ≤ tScale*H.a*f+tScale*H.b*k := by
    unfold f k
    rw [Int.cast_sub,Int.cast_add,Int.cast_add]
    exact ht.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (three_down hs) _) (mult0 ha)) _)
  obtain ⟨hU,sU,hV,sV⟩ := raised_pair ha hb hp he
  have hs₀ : 0 ≤ (tScale:ℝ)*H.s := mul_nonneg hn₀ (abs_nonneg _)
  have hh : (tScale:ℝ)*H.s ≤ top := by
    refine strict_top (m := m+ρ) (g := k) (C := C) hU hV ?_ (num hp).le hs₀ hu ?_
    · rw [Int.cast_add];exact add_nonneg hf₀ (num (rho_pos hl)).le
    unfold k
    rw [Int.cast_add,Int.cast_add]
    exact ht
  exact ⟨hU,sU,hV,sV,by exact_mod_cast hs₀.trans hh,hh⟩

