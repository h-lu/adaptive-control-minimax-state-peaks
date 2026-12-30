module

public import PeakReview.Proofs.TerminalEntry
public import PeakReview.Proofs.RayCuts

/-! Outward bounds for products constraining the reciprocal radius. -/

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

namespace E7

local notation "N₀" => tScale
variable {J I : ZI} {i : Fin 32} {j : Fin 2} {p : Bool}

theorem product_lo (hn : 0 < N) (hp : 0 < a) (hu : (N:ℝ)*a ≤ u)
    (hb : 0 ≤ b) (hc : (k:ℝ) ≤ a*b) :
    ((k*N*N/u:ℤ):ℝ) ≤ N*b := by
  have hn₀ := num hn
  have hu' : 0 < u := Int.cast_pos.mp ((mul_pos hn₀ hp).trans_le hu)
  apply floor hu'
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hn₀.le hn₀.le),
    mul_le_mul_of_nonneg_left hu (mul_nonneg hn₀.le hb)]

theorem product_hi (hn : 0 < N) (hl : 0 < l) (ha : (l:ℝ) ≤ N*a)
    (hb : 0 ≤ b) (hc : a*b ≤ k) :
    (N:ℝ)*b ≤ (roundUp (k*N*N) l:ℝ) := by
  apply ceil hl
  push_cast
  have hn₀ := (num hn).le
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hn₀ hn₀),
    mul_le_mul_of_nonneg_left ha (mul_nonneg hn₀ hb)]

theorem reciprocal_lo (hn : 0 < N) (hp : 0 < a) (hu : (N:ℝ)*a ≤ u)
    (hb : 0 ≤ b) (hc : 1 ≤ a*b) : ((N*N/u:ℤ):ℝ) ≤ N*b := by
  simpa only [one_mul] using product_lo hn hp hu hb (k := 1) (by simpa only [Int.cast_one] using hc)

theorem reciprocal_hi (hn : 0 < N) (hl : 0 < l) (ha : (l:ℝ) ≤ N*a)
    (hb : 0 ≤ b) (hc : a*b ≤ 1) : (N:ℝ)*b ≤ (roundUp (N*N) l:ℝ) := by
  simpa only [one_mul] using product_hi hn hl ha hb (k := 1) (by simpa only [Int.cast_one] using hc)

theorem q_hi_pos (hn : 0 < N) (hq : 0 < q) (h : holdsI N Z q) : 0 < Z.hi :=
  Int.cast_pos.mp ((mul_pos (num hn) hq).trans_le h.2)

theorem modest (hs : sub (termQ D) Z) : N₀/4 ≤ Z.lo ∧ Z.hi ≤ 3*N₀/4 := by
  unfold termQ at hs
  split at hs
  · exact ⟨hs.1,hs.2.trans (by decide)⟩
  exact ⟨(by decide : N₀/4 ≤ N₀/2).trans hs.1,hs.2⟩

theorem start_cases (ht : termDomain D H) :
    (D = 2 → 1/H.q ≤ ‖H.z‖ ∧ ‖H.z‖ ≤ 3/(2-H.q) ∧ 1 ≤ ‖H.v‖) ∧
    (D = 1 → 1 ≤ ‖H.z‖ ∧ ‖H.z‖ ≤ 1/H.q ∧ 2 ≤ oneNorm H.v) ∧
    (D ≠ 2 → 1+H.q/2 ≤ ‖H.v‖) ∧
    (D ≠ 2 → D ≠ 1 → 2+2/H.q ≤ oneNorm H.v) := by
  rcases ht.1 with ⟨rfl,_,_,hh,hf⟩|⟨rfl,_,hl,hu,hh,hf⟩|⟨rfl,_,hl,hu,hf⟩|⟨rfl,_,_,_,hh,hf⟩
  · exact ⟨by simp,by simp,fun _ => hf,fun _ _ => hh⟩
  · exact ⟨by simp,fun _ => ⟨hl,hu,hh⟩,fun _ => hf,by simp⟩
  · exact ⟨fun _ => ⟨hl,hu,hf⟩,by simp,by simp,by simp⟩
  exact ⟨by simp,by simp,fun _ => hf,fun _ _ => hh⟩

