module

public import PeakReview.Proofs.SliceOrder

/-! Widths and endpoint loss on an ordered section, including tied ratios and boundary slices. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick.Slice

variable {H M L A B C r α β γ a b c t X Y Z : ℝ}

def span (H N r : ℝ) := min (min (2*H) (2*N)) (H+N-|r|)

theorem cap_sum (H N r : ℝ) : cap H N r + cap H N (-r) = span H N r := by
  have h₁ : cap H N r ≤ H := min_le_left ..
  have h₂ : cap H N (-r) ≤ H := min_le_left ..
  have h₃ : cap H N r ≤ r+N := min_le_right ..
  have h₄ : cap H N (-r) ≤ -r+N := min_le_right ..
  apply le_antisymm
  · refine le_min (le_min (by linarith) (by linarith)) ?_
    rcases le_total 0 r with hr|hr
    · rw [abs_of_nonneg hr];linarith
    rw [abs_of_nonpos hr];linarith
  have hs : span H N r ≤ H+N-|r| := min_le_right ..
  have hh : span H N r ≤ 2*H := (min_le_left ..).trans (min_le_left ..)
  have hn : span H N r ≤ 2*N := (min_le_left ..).trans (min_le_right ..)
  unfold cap
  rw [min_def,min_def]
  split_ifs <;> linarith [le_abs_self r,neg_le_abs r]

theorem radius (ha : β ≤ α) (hb : γ ≤ β) (hne : (values H M L r α β γ).Nonempty) :
    rad (values H M L r α β γ) =
      ((α-β)*span H (M+L) r + (β-γ)*span L (H+M) r)/2 := by
  obtain ⟨hs,hi⟩ := endpoints ha hb hne
  rw [rad,hs,hi,top,top,neg_neg,←cap_sum,←cap_sum]
  ring

def drops (H N a b r u : ℝ) :=
  ∀ s, |s| = |r| → cap (H-a) (N-b) s + u ≤ cap H N s

theorem basic (H N r : ℝ) (h : a ≤ b) : drops H N a b r a := by
  intro s _
  exact le_min (by linarith only [show cap (H-a) (N-b) s ≤ H-a from min_le_left ..])
    (by linarith only [h,show cap (H-a) (N-b) s ≤ s+(N-b) from min_le_right ..])

theorem extra {N : ℝ} (r : ℝ) :
    drops H N a b r (b-max 0 (min (b-a) (N+|r|-H))) := by
  intro s hs
  have hf : cap (H-a) (N-b) s ≤ H-a := min_le_left ..
  have hg : cap (H-a) (N-b) s ≤ s+(N-b) := min_le_right ..
  have ht : s ≤ |r| := (le_abs_self _).trans_eq hs
  refine le_min ?_ (by linarith only [hg,le_max_left (0:ℝ) (min (b-a) (N+|r|-H))])
  have hm := le_max_right (0:ℝ) (min (b-a) (N+|r|-H))
  rcases le_total (b-a) (N+|r|-H) with h₀|h₀
  · rw [min_eq_left h₀] at hm ⊢
    linarith only [hm,hf]
  rw [min_eq_right h₀] at hm ⊢
  linarith only [hm,hg,ht]

theorem narrow_top (ha : β ≤ α) (hb : γ ≤ β)
    (ht : t ∈ values (H-A) (M-B) (L-C) r α β γ)
    (hu : drops H (M+L) A (B+C) r a) (hv : drops L (H+M) C (A+B) r b) :
    t+((α-β)*a+(β-γ)*b) ≤ top H M L r α β γ := by
  have he := below ha hb ht
  unfold top at *
  rw [show M-B+(L-C) = M+L-(B+C) by ring,show H-A+(M-B) = H+M-(A+B) by ring] at he
  linarith only [he,mul_le_mul_of_nonneg_left (hu r rfl) (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left (hv (-r) (abs_neg _)) (sub_nonneg.mpr hb)]

theorem loss (ha : β ≤ α) (hb : γ ≤ β) (hne : (values H M L r α β γ).Nonempty)
    (ht : t ∈ values (H-A) (M-B) (L-C) r α β γ)
    (hu : drops H (M+L) A (B+C) r a) (hv : drops L (H+M) C (A+B) r b) :
    (α-β)*a+(β-γ)*b ≤ rad (values H M L r α β γ) - |t-mid (values H M L r α β γ)| := by
  obtain ⟨hs,hi⟩ := endpoints ha hb hne
  rw [le_sub_comm,abs_le,mid,rad,hs,hi]
  have h₁ := narrow_top ha hb ht hu hv
  have h₂ := narrow_top ha hb (opp ht)
    (show drops H (M+L) A (B+C) (-r) a from by rwa [drops,abs_neg])
    (show drops L (H+M) C (A+B) (-r) b from by rwa [drops,abs_neg])
  constructor <;> linarith only [h₁,h₂]

