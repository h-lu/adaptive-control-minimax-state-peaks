module

public import PeakReview.Proofs.MixMain
public import PeakReview.Proofs.TermData

/-! The later acceptance test and the necessary conditions of a strict violation. -/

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

theorem term_floor (hn : 0 < N) (hx : X.hi ≤ N) (hy : Y.hi ≤ N)
    (hl : 0 ≤ l) (hq : (l:ℝ) ≤ N*q) :
    ((l*(2*N*N+(2*N-X.hi-Y.hi)*l)/N : ℤ) : ℝ) ≤
      (N:ℝ)*q*(2*N+(2*N-X.hi-Y.hi)*q) := by
  apply floor hn
  push_cast
  have h₀ := room hn hx hy
  rw [mul_right_comm ((N:ℝ)*q),mul_assoc (N:ℝ) q]
  have hn₀ := num hn
  calc
    _ ≤ (N:ℝ)*q*(2*N*N+(2*N-X.hi-Y.hi)*(N*q)) := by
      have hl' := nonneg hl
      have hq₀ := hl'.trans hq
      exact mul_le_mul hq (add_le_add_right (mul_le_mul_of_nonneg_left hq h₀) _)
        (by positivity) hq₀
    _ = _ := by ring

theorem term_main (hn : 0 < N)
    (ha : magIn N X a) (hb : magIn N Y b) (hx : X.hi ≤ N) (hy : Y.hi ≤ N)
    (hs : s ≤ q^2) (hf₀ : s/2 ≤ F) (hg₀ : 0 ≤ G)
    (hf : (N:ℝ)*F ≤ m) (hg : (N:ℝ)*G ≤ g) (hr : (r:ℝ) ≤ N*s)
    (hl : 0 ≤ l) (hq : (l:ℝ) ≤ N*q)
    (hp : X.hi*(2*m-3*r)+2*Y.hi*g ≤ 2*(l*(2*N*N+(2*N-X.hi-Y.hi)*l)/N)) :
    a*(F-3*s/2)+b*G ≤ q*(2+(2-a-b)*q) := by
  have hn₀ := num hn
  have h₁ := mul_le_mul_of_nonneg_right ha.2.2
    (mul_nonneg hn₀.le (show 0 ≤ 2*F-3*s+2*q^2 by linarith only [hs,hf₀]))
  have h₂ := mul_le_mul_of_nonneg_right hb.2.2 (mul_nonneg hn₀.le (add_nonneg hg₀ (sq_nonneg q)))
  have h₃ := mul_le_mul_of_nonneg_left
    (show 2*(N:ℝ)*F-3*N*s ≤ 2*m-3*r by linarith only [hf,hr]) (hi0 ha)
  have h₄ := mul_le_mul_of_nonneg_left hg (hi0 hb)
  have h₅ := term_floor hn hx hy hl hq
  have h₆ := Int.cast_le (R := ℝ) |>.mpr hp
  rw [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,
    Int.cast_mul,Int.cast_mul] at h₆
  norm_num only [Int.cast_ofNat] at h₆
  apply le_of_mul_le_mul_left _ (mul_pos hn₀ hn₀)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem G_nonneg (H : Later) : 0 ≤ H.G := div_nonneg (abs_nonneg _) (by norm_num)
theorem F_nonneg (H : Later) : 0 ≤ H.F := div_nonneg (abs_nonneg _) (by norm_num)

theorem termAcceptance : Claim.termAcceptance := by
  intro d h hd A B f g s q N ha hb ha' hb' hf hg hs hq hq' ht
  have H := data hd
  have h₀ := num tpos
  rw [termPass,decide_eq_true_eq] at ht
  rcases ht with ht|ht|ht
  · have ho := Int.cast_lt (R := ℝ) |>.mpr ht
    rw [Int.cast_mul,Int.cast_ofNat] at ho
    exfalso
    linarith only [ho,hf,hs,mul_le_mul_of_nonneg_left H.fs h₀.le]
  · have hge := (mul_nonneg h₀.le (G_nonneg h)).trans hg
    exact False.elim (ht.not_ge (by exact_mod_cast hge))
  exact term_main tpos ha hb ha' hb' H.s H.fs (G_nonneg h) hf hg hs hq hq' ht

