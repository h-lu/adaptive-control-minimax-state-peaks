module

public import PeakReview.Proofs.Contract

/-! Determinant enclosures and the two cuts from coordinate elimination. -/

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

theorem scales (hn : 0 < N) (hd : d=N ∨ d=1) :
    0 < d ∧ 0 < N/d ∧ N*d*(N/d)=N*N := by
  rcases hd with rfl|rfl
  · simp [hn,hn.ne']
  simp [hn]

theorem det (hn : 0 < N) (hd : d=N ∨ d=1) (hv : directRay N P v) (hz : directRay N Q z) :
    holdsI (N*d) (crossI (N/d) P Q) (cross v z) := by
  obtain ⟨_,hk,he⟩ := scales hn hd
  have h₁ := signed (divide (times (direct_x hv) hz.1.2.2).2 hk he) Q.pos
  have h₂ := signed (divide (times hv.1.2.2 (direct_x hz)).2 hk he) P.pos
  have h₃ : v 0*z 1 = orient Q.pos (v 0*|z 1|) := by
    conv => lhs;rw [direct_y hz]
    simp only [orient];split <;> simp
  have h₄ : v 1*z 0 = orient P.pos (|v 1| *z 0) := by
    conv => lhs;rw [direct_y hv]
    simp only [orient];split <;> simp
  rw [cross,h₃,h₄]
  exact diff h₁ h₂

theorem scaled_elim (hn : 0 < N) (i : Fin 2)
    (hr : (N:ℝ)*|f ⬝ᵥ v| ≤ r) (hg : (N:ℝ)*|f ⬝ᵥ z| ≤ g) :
    (N:ℝ)*(|f (other i)| * |cross v z|) ≤ |v i| *g+|z i| *r := by
  rw [←Slab.dot_index]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (num hn).le)
  rw [abs_mul,abs_mul,mul_add,←mul_assoc,←mul_assoc,add_comm,mul_comm |v i|,mul_comm |z i|]
  exact add_le_add (mul_le_mul_of_nonneg_right hg (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hr (abs_nonneg _))

theorem cap_elim (hn : 0 < N) (hd : 0 < d) (h : magIn N U a)
    (hv : magIn N X s) (hz : magIn N Y t) (hr : 0 ≤ (r:ℝ)) (hg : 0 ≤ (g:ℝ))
    (he : (N:ℝ)*(a*|c|) ≤ s*g+t*r) (hm : ((N*d:ℤ):ℝ)*|c| ≤ m) :
    ((N*d:ℤ):ℝ)*|c| ≤ ((if 0 < U.lo then
      min m (roundUp (d*(X.hi*g+Y.hi*r)) U.lo) else m : ℤ) : ℝ) := by
  split
  · next hl =>
    rw [Int.cast_min]
    refine le_min hm (ceil hl ?_)
    simp only [Int.cast_mul,Int.cast_add]
    calc
      _ ≤ (N:ℝ)*d*|c| *(N*a) := mul_le_mul_of_nonneg_left h.2.1
        (mul_nonneg (mul_pos (num hn) (num hd)).le (abs_nonneg _))
      _ = (d:ℝ)*(N*(N*(a*|c|))) := by ring
      _ ≤ (d:ℝ)*(N*(s*g+t*r)) := by gcongr
      _ = d*(N*s*g+N*t*r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hv.2.2 hg)
        (mul_le_mul_of_nonneg_right hz.2.2 hr)) (num hd).le
  exact hm

theorem tighten (hn : 0 < N) (hd : 0 < d) (hv : rayIn N P v) (hz : rayIn N Q z)
    (ha : magIn N U a) (hb : magIn N V b)
    (hr : (N:ℝ)*|planePair a b ⬝ᵥ v| ≤ r) (hg : (N:ℝ)*|planePair a b ⬝ᵥ z| ≤ g)
    (hx : holdsI (N*d) X (cross v z)) :
    holdsI (N*d) (tightenI d P Q U V r g X) (cross v z) := by
  have hr0 := (mul_nonneg (num hn).le (abs_nonneg _)).trans hr
  have hg0 := (mul_nonneg (num hn).le (abs_nonneg _)).trans hg
  have h₁ := scaled_elim hn 1 hr hg
  have h₂ := scaled_elim hn 0 hr hg
  simp [other,planePair,
    abs_of_nonneg (value0 hn ha),abs_of_nonneg (value0 hn hb)] at h₁ h₂
  have hu := cap_elim hn hd ha hv.2.2 hz.2.2 hr0 hg0 h₁ (absolute (mul_pos hn hd) hx).2.2
  have hu' := cap_elim hn hd hb hv.2.1 hz.2.1 hr0 hg0 h₂ hu
  rw [←abs_of_pos (num (mul_pos hn hd)),←abs_mul] at hu'
  simp only [holdsI,tightenI,Int.cast_max,Int.cast_min,Int.cast_neg]
  exact ⟨max_le hx.1 (abs_le.mp hu').1,le_min hx.2 (abs_le.mp hu').2⟩

theorem determinantCuts : Claim.determinantCuts := by
  intro N d P Q v z A B a b r g hn hd hv hz ha hb hr hg _
  have ht := det hn hd hv hz
  exact ⟨ht,tighten hn (scales hn hd).1 hv.1 hz.1 ha hb hr hg ht⟩

