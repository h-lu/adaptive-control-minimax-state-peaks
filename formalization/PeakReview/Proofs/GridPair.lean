module

public import PeakReview.Proofs.MeasureSource

/-! Pair separation and midpoint estimates from upper and lower supports. -/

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

theorem half_up (h : (N:ℝ)*a ≤ k) : (N:ℝ)*(a/2) ≤ (roundUp k 2:ℝ) := by
  apply ceil (by decide)
  push_cast
  linarith only [h]

theorem sum_up (h : (N:ℝ)*a ≤ k) (h' : (N:ℝ)*b ≤ l) :
    (N:ℝ)*(a+b) ≤ ((k+l:ℤ):ℝ) := by
  rw [mul_add,Int.cast_add];exact add_le_add h h'

theorem diff_up (h : (N:ℝ)*a ≤ k) (h' : (l:ℝ) ≤ N*b) :
    (N:ℝ)*(a-b) ≤ ((k-l:ℤ):ℝ) := by
  rw [mul_sub,Int.cast_sub];exact sub_le_sub h h'

theorem max_up (hn : 0 < N) (h : (N:ℝ)*a ≤ k) (h' : (N:ℝ)*b ≤ l) :
    (N:ℝ)*max a b ≤ ((max k l:ℤ):ℝ) := by
  rw [mul_max_of_nonneg _ _ (num hn).le,Int.cast_max];exact max_le_max h h'

theorem min_up (h : (N:ℝ)*a ≤ k) (h' : (N:ℝ)*a ≤ l) :
    (N:ℝ)*a ≤ ((min k l:ℤ):ℝ) := by
  rw [Int.cast_min];exact le_min h h'

theorem full_of (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (h : (sliced z c (1-a) (1-b) (1-s)).Nonempty) :
    (sliced z c 1 1 1).Nonempty := by
  obtain ⟨f,hf⟩ := h
  exact ⟨_,enlarge (sub_le_self _ ha) (sub_le_self _ hb) (sub_le_self _ hs) hf⟩

theorem opposite_of (h : (sliced z c a b e).Nonempty) : (sliced z (-c) a b e).Nonempty := by
  obtain ⟨f,hf⟩ := h
  exact ⟨_,Slab.opposite hf⟩

theorem sum_pair (hs : (sliced z c a b e).Nonempty) (v : Point) :
    0 ≤ supportAt v z c a b e + supportAt v z (-c) a b e := by
  obtain ⟨f,hf⟩ := hs
  linarith only [Slab.support hf v,Slab.lower_support hf v]

namespace Source
variable (S : Source fine N P Q Z v z)
include S

theorem radius (hc : holdsI N X c) (hs : (sliced z c 1 1 1).Nonempty) :
    (N:ℝ)*measuredRad v z c ≤ (roundUp ((measuredI fine N P Q Z X N N N).hi+
      (measuredI fine N P Q Z (negI X) N N N).hi) 2:ℝ) := by
  have ht := half_up (sum_up (S.full hc hs).2 (S.full (neg hc) (opposite_of hs)).2)
  rw [measuredRad]
  rcases front_support S.vec S.obs with h|h
  · simpa only [h] using ht
  simpa only [h,neg_neg,add_comm (supportAt v z (-c) 1 1 1)] using ht

theorem half_bias {K : ℤ} (hc : holdsI N X c) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hg : s ∈ Set.Icc (0:ℝ) 1)
    (hA : (A:ℝ) ≤ N*a) (hB : (B:ℝ) ≤ N*b) (hK : (K:ℝ) ≤ N*s)
    (ha₀ : 0 ≤ A) (hb₀ : 0 ≤ B) (hs : (sliced z c (1-a) (1-b) (1-s)).Nonempty) (Y : ZI) :
    let u := fromSlabI fine N P Q Z X Y A B K
    0 ≤ u.pairSum ∧ (N:ℝ)*halfBound v z c a b s ≤ u.half ∧
      (N:ℝ)*biasBound v z c a b s ≤ u.bias := by
  have h₀ := S.reduced hc ha.2 hb.2 hg.2 hA hB hK ha₀ hb₀ hs
  have h₁ := S.reduced (neg hc) ha.2 hb.2 hg.2 hA hB hK ha₀ hb₀ (opposite_of hs)
  have h₂ := S.full hc (full_of ha.1 hb.1 hg.1 hs)
  have h₃ := S.full (neg hc) (opposite_of (full_of ha.1 hb.1 hg.1 hs))
  have hh := half_up (max_up S.scale (sum_up h₀ h₃.2) (sum_up h₁ h₂.2))
  have hq := max_up S.scale (sum_up h₀ (half_up (diff_up h₃.2 h₂.1)))
    (sum_up h₁ (half_up (diff_up h₂.2 h₃.1)))
  intro _
  refine ⟨up_nonneg S.scale (sum_pair (front_nonempty S.obs hs) (front P v)) (sum_up h₀ h₁),?_⟩
  rcases front_support S.vec S.obs with h|h
  · simp only [h] at hh hq;exact ⟨hh,hq⟩
  simp only [h,neg_neg] at hh hq
  rw [halfBound,biasBound]
  dsimp only
  rw [max_comm,max_comm (supportAt v z c (1-a) (1-b) (1-s)+(_-_)/2)]
  exact ⟨hh,hq⟩

