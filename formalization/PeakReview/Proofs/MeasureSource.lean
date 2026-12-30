module

public import PeakReview.Proofs.SupportOuter

/-! Support evaluations at exact unit caps and at enlarged pair caps. -/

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

variable {h L M δ α β γ : ℝ} {fine : Bool} {I J : ZI}

structure Source (fine : Bool) (N : ℤ) (P Q : Ray) (Z : ZI) (v z : Point) : Prop where
  scale : 0 < N
  vec : rayIn N P v
  obs : rayIn N Q z
  det : magIn (N*(if fine then N else 1)) Z |cross v z|
  box : fine = false → oneNorm v ≤ 50

variable {K : ℤ}

theorem front_x (P : Ray) (v : Point) : |front P v 0| = |v 0| := abs_abs _
theorem front_y (P : Ray) (v : Point) : |front P v 1| = |v 1| := by
  simp only [front,Matrix.cons_val_one,Matrix.cons_val_zero,orient];split <;> simp

theorem comp_upper (_hn : 0 < N) (h : (k:ℝ) ≤ N*a) :
    (N:ℝ)*(1-a) ≤ ((N-k:ℤ):ℝ) := by
  rw [Int.cast_sub];linarith only [h]

theorem comp_half (hn : 0 < N) (h : (k:ℝ) ≤ N*a) :
    (N:ℝ)*(1-a/2) ≤ ((N-k/2:ℤ):ℝ) := comp_upper hn (by rw [←mul_div_assoc];exact half_down h)

theorem comp_le (hn : 0 < N) (ha : 0 ≤ k) : ((N-k:ℤ):ℝ)/N ≤ 1 := by
  rw [div_le_iff₀ (num hn),Int.cast_sub,one_mul]
  exact sub_le_self _ (nonneg ha)

theorem comp0 (hn : 0 < N) (ha : a ≤ 1) (hk : (k:ℝ) ≤ N*a) : 0 ≤ N-k :=
  up_nonneg hn (sub_nonneg.mpr ha) (comp_upper hn hk)

namespace Source
variable (S : Source fine N P Q Z v z)

include S

theorem measure (hc : holdsI N X c) (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 0 ≤ E)
    (ha' : (A:ℝ)/N ≤ 1) (hb' : (B:ℝ)/N ≤ 1)
    (hs : (sliced z c (A/N) (B/N) (E/N)).Nonempty) :
    holdsI N (measuredI fine N P Q Z X A B E)
      (supportAt (front P v) (front Q z) c (A/N) (B/N) (E/N)) := by
  have ht := S.det
  rw [←front_cross S.vec S.obs] at ht
  refine (measuredCuts fine N P Q _ _ Z X c A B E S.scale (direct S.vec)
    (direct S.obs) hc ha hb he ht ?_ (front_nonempty S.obs hs)).1
  intro hf
  rw [front_x,front_y]
  exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha')
    (mul_le_of_le_one_left (abs_nonneg _) hb')).trans (S.box hf)

theorem full (hc : holdsI N X c) (hs : (sliced z c 1 1 1).Nonempty) :
    holdsI N (measuredI fine N P Q Z X N N N)
      (supportAt (front P v) (front Q z) c 1 1 1) := by
  have he := div_self (num S.scale).ne'
  simpa only [he] using S.measure hc S.scale.le S.scale.le S.scale.le he.le he.le
    (by simpa only [he] using hs)

theorem reduced (hc : holdsI N X c) (ha : a ≤ 1) (hb : b ≤ 1) (hg : s ≤ 1)
    (hA : (A:ℝ) ≤ N*a) (hB : (B:ℝ) ≤ N*b) (hK : (K:ℝ) ≤ N*s)
    (ha₀ : 0 ≤ A) (hb₀ : 0 ≤ B) (hs : (sliced z c (1-a) (1-b) (1-s)).Nonempty) :
    (N:ℝ)*supportAt (front P v) (front Q z) c (1-a) (1-b) (1-s) ≤
      (measuredI fine N P Q Z X (N-A) (N-B) (N-K)).hi := by
  have hn := S.scale
  have h₁ := over hn (comp_upper hn hA)
  have h₂ := over hn (comp_upper hn hB)
  have h₃ := over hn (comp_upper hn hK)
  obtain ⟨f,hf⟩ := hs
  exact (mul_le_mul_of_nonneg_left (support_le h₁ h₂ h₃ (front_nonempty S.obs ⟨f,hf⟩)
    (front P v)) (num hn).le).trans
    (S.measure hc (comp0 hn ha hA) (comp0 hn hb hB) (comp0 hn hg hK)
      (comp_le hn ha₀) (comp_le hn hb₀) ⟨_,enlarge h₁ h₂ h₃ hf⟩).2

