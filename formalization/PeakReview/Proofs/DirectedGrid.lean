module

public import PeakReview.Proofs.TerminalStart
public import PeakReview.Proofs.MeshCaps

/-! An outward directed quotient is an upper bound for the signed objective. -/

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

theorem upper_product (hn : 0 < N) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : (N:ℝ)*a ≤ A) (hb' : (N:ℝ)*b ≤ B) : (N:ℝ)*a*(N*b) ≤ A*B :=
  mul_le_mul ha' hb' (mul_nonneg (num hn).le hb)
    ((mul_nonneg (num hn).le ha).trans ha')

theorem directed_num (hn : 0 < N) (hx : magIn N X b) (hy : magIn N Y a)
    (hl : 0 < Y.lo) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hc' : (N:ℝ)*c ≤ k) (hq' : (N:ℝ)*q ≤ m) (ht : (l:ℝ) ≤ N*t)
    (he : |s*a+t*b| ≤ q*c) :
    let r := m*k-l*(if 0 ≤ l then X.lo else X.hi)
    (N:ℝ)*s ≤ (roundUp r (if 0 ≤ r then Y.lo else Y.hi):ℝ) := by
  intro r
  have h : (N:ℝ)*s*((1:ℤ)*(N*a)) ≤ r := by
    rw [Int.cast_one,one_mul]
    unfold r
    rw [Int.cast_sub,Int.cast_mul]
    have hp := upper_product hn hq hc hq' hc'
    have h₁ := prod_low hx ht
    have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) (sq_nonneg (N:ℝ))
    linarith only [h₁,h₂,hp]
  simpa only [one_mul] using ratio_high (by decide : (0:ℤ)<1) hy hl h

theorem oriented_abs (pos σ : Bool) (s t a b : ℝ) :
    |orient pos s*orient σ a+t*orient (!pos) (orient σ b)| = |s*a-t*b| := by
  cases pos <;> cases σ <;> simp only [orient,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte,mul_neg,neg_mul,neg_neg,sub_eq_add_neg]
  all_goals rw [←abs_neg (s*a+ -(t*b)),neg_add,neg_neg]

theorem directed (hx : holdsI N₀ X b) (hy : holdsI N₀ Y a)
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hc' : (N₀:ℝ)*c ≤ k) (hq' : (N₀:ℝ)*q ≤ m)
    (ht : (l:ℝ) ≤ N₀*t) (he : |s*a-t*b| ≤ q*c)
    (hs : (N₀:ℝ)*orient p s ≤ u) :
    (N₀:ℝ)*orient p s ≤ directedI u X Y m k l p := by
  let σ := decide (0 ≤ Y.hi)
  let j := signedI σ Y
  let n := signedI (!p) (signedI σ X)
  let r := m*k-l*(if 0 ≤ l then n.lo else n.hi)
  change (N₀:ℝ)*orient p s ≤
    ((if j.lo ≤ 0 ∨ n.lo < 0 then u else
      max (-50*N₀) (min u (roundUp r (if 0 ≤ r then j.lo else j.hi))) : ℤ):ℝ)
  split
  · exact hs
  next hf =>
    push Not at hf
    have hx' : magIn N₀ n (orient (!p) (orient σ b)) := ⟨hf.2,signed (signed hx _) _⟩
    have hy' : magIn N₀ j (orient σ a) := ⟨hf.1.le,signed hy _⟩
    rw [Int.cast_max,Int.cast_min]
    exact le_max_of_le_right (le_min hs (directed_num tpos hx' hy' hf.1 hc hq hc' hq' ht
      ((oriented_abs p σ s t a b).le.trans he)))

