module

public import PeakReview.Proofs.PickData

/-! Order the three ratios of a linearly constrained box and attain both extremes. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick.Slice

variable {H M L A B C r α β γ a b c t X Y Z : ℝ}

def values (H M L r α β γ : ℝ) : Set ℝ :=
  {t | ∃ X Y Z, |X| ≤ H ∧ |Y| ≤ M ∧ |Z| ≤ L ∧ X+Y+Z = r ∧ α*X+β*Y+γ*Z = t}

theorem swap (H M L r α β γ : ℝ) :
    values H M L r α β γ = values M H L r β α γ := by
  ext t
  constructor <;> rintro ⟨X,Y,Z,hx,hy,hz,hs,ht⟩ <;>
    exact ⟨Y,X,Z,hy,hx,hz,by linarith,by linarith⟩

theorem last (H M L r α β γ : ℝ) :
    values H M L r α β γ = values H L M r α γ β := by
  ext t
  constructor <;> rintro ⟨X,Y,Z,hx,hy,hz,hs,ht⟩ <;>
    exact ⟨X,Z,Y,hx,hz,hy,by linarith,by linarith⟩

theorem opp (h : t ∈ values H M L r α β γ) : -t ∈ values H M L (-r) α β γ := by
  obtain ⟨X,Y,Z,hx,hy,hz,hs,ht⟩ := h
  exact ⟨-X,-Y,-Z,by simpa,by simpa,by simpa,by linarith,by linarith⟩

theorem possible (h : (values H M L r α β γ).Nonempty) :
    0 ≤ H ∧ 0 ≤ M ∧ 0 ≤ L ∧ |r| ≤ H+M+L := by
  obtain ⟨_,X,Y,Z,hx,hy,hz,rfl,_⟩ := h
  exact ⟨(abs_nonneg _).trans hx,(abs_nonneg _).trans hy,(abs_nonneg _).trans hz,
    (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hx hy)) hz)⟩

def cap (H N r : ℝ) := min H (r+N)

def top (H M L r α β γ : ℝ) :=
  β*r+(α-β)*cap H (M+L) r+(β-γ)*cap L (H+M) (-r)

theorem below (ha : β ≤ α) (hb : γ ≤ β) (h : t ∈ values H M L r α β γ) :
    t ≤ top H M L r α β γ := by
  obtain ⟨X,Y,Z,hx,hy,hz,rfl,rfl⟩ := h
  rw [abs_le] at hx hy hz
  have h₁ : X ≤ cap H (M+L) (X+Y+Z) := le_min hx.2 (by linarith)
  have h₂ : -Z ≤ cap L (H+M) (-(X+Y+Z)) := le_min (by linarith) (by linarith)
  unfold top
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hb)]

theorem attained (h : (values H M L r α β γ).Nonempty) :
    top H M L r α β γ ∈ values H M L r α β γ := by
  obtain ⟨hH,hM,hL,hr⟩ := possible h
  rw [abs_le] at hr
  let U := cap H (M+L) r
  let V := cap L (H+M) (-r)
  have h₁ : |U| ≤ H := abs_le.mpr ⟨le_min (by linarith) (by linarith),min_le_left ..⟩
  have h₂ : |-V| ≤ L := by
    rw [abs_neg];exact abs_le.mpr ⟨le_min (by linarith) (by linarith),min_le_left ..⟩
  refine ⟨U,r-U+V,-V,h₁,?_,h₂,by ring,?_⟩
  · unfold U V cap
    rw [abs_le]
    rcases le_total H (r+(M+L)) with h|h <;>
      rcases le_total L (-r+(H+M)) with k|k <;>
      first | rw [min_eq_left h,min_eq_left k];constructor <;> linarith
            | rw [min_eq_left h,min_eq_right k];constructor <;> linarith
            | rw [min_eq_right h,min_eq_left k];constructor <;> linarith
            | rw [min_eq_right h,min_eq_right k];constructor <;> linarith
  unfold top U V;ring

theorem endpoints (ha : β ≤ α) (hb : γ ≤ β) (h : (values H M L r α β γ).Nonempty) :
    sSup (values H M L r α β γ) = top H M L r α β γ ∧
    sInf (values H M L r α β γ) = -top H M L (-r) α β γ := by
  have hh : (values H M L (-r) α β γ).Nonempty := h.elim (fun _ he => ⟨_,opp he⟩)
  exact ⟨IsGreatest.csSup_eq ⟨attained h,fun _ ht => below ha hb ht⟩,
    IsLeast.csInf_eq ⟨by simpa only [neg_neg] using opp (attained hh),
      fun _ ht => neg_le.mp (below ha hb (opp ht))⟩⟩

