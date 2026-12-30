module

public import PeakReview.Proofs.RayCuts

/-! Sign symmetries of the measured supports and existence of a row for feasible centers. -/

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

theorem sliced_neg (z : Point) (c a b e : ℝ) :
    sliced (-z) c a b e = sliced z (-c) a b e := by
  ext f
  simp only [sliced,Set.mem_ofPred_eq,dotProduct_neg,neg_sub_left,abs_neg,sub_neg_eq_add]
  rw [add_comm]

theorem support_neg (v z : Point) (c a b e : ℝ) :
    supportAt (-v) z c a b e = supportAt v z (-c) a b e := by
  unfold supportAt
  congr 1
  ext w
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨-f,Slab.opposite hf,by simp only [neg_dotProduct,dotProduct_neg]⟩
  rintro ⟨f,hf,rfl⟩
  exact ⟨-f,by simpa only [neg_neg] using Slab.opposite hf,by simp only [neg_dotProduct,dotProduct_neg,neg_neg]⟩

theorem front_support (hv : rayIn N P v) (hz : rayIn N Q z) :
    (∀ a b e c, supportAt (front P v) (front Q z) c a b e = supportAt v z c a b e) ∨
    (∀ a b e c, supportAt (front P v) (front Q z) c a b e = supportAt v z (-c) a b e) := by
  rcases front_cases hv with h|h <;> rcases front_cases hz with k|k
  · left;intro a b e c;conv => rhs;rw [h,k]
  · right;intro a b e c
    conv => rhs;rw [h,k,supportAt,sliced_neg,neg_neg]
    rfl
  · right;intro a b e c
    conv => rhs;rw [h,k,support_neg,neg_neg]
  left;intro a b e c
  conv => rhs;rw [h,k,support_neg,supportAt,sliced_neg,neg_neg]
  rfl

theorem front_nonempty (hz : rayIn N Q z) (hs : (sliced z c a b e).Nonempty) :
    (sliced (front Q z) c a b e).Nonempty := by
  rcases front_cases hz with h|h
  · exact h ▸ hs
  have hh := h ▸ hs
  rw [sliced_neg] at hh
  obtain ⟨p,hp⟩ := hh
  exact ⟨-p,by simpa only [neg_neg] using Slab.opposite hp⟩

theorem exists_row (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hc : 0 ≤ c)
    (h : c ≤ e+a*|z 0|+b*|z 1|) : (sliced z c a b e).Nonempty := by
  by_cases ht : c ≤ e
  · exact ⟨0,by simpa [sliced,abs_of_nonneg hc] using And.intro ha (And.intro hb ht)⟩
  let L := a*|z 0|+b*|z 1|
  have hl : 0 < L := by unfold L;linarith only [ht,h]
  let t₀ := (c-e)/L
  have h₀ : 0 ≤ t₀ := div_nonneg (sub_nonneg.mpr (not_le.mp ht).le) hl.le
  have h₁ : t₀ ≤ 1 := (div_le_iff₀ hl).mpr (by unfold L;linarith only [h])
  let p : Point := ![a*sign (z 0),b*sign (z 1)]
  have hp : p ⬝ᵥ z = L := by
    simp only [p,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_assoc,
      show ∀ a, sign a*a=|a| from outward_mul]
    rfl
  refine ⟨t₀ • p,?_,?_,?_⟩
  · change |t₀*(a*sign (z 0))| ≤ a
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg h₀,show |sign (z 0)|=1 from outward_abs _,mul_one]
    exact mul_le_of_le_one_left ha h₁
  · change |t₀*(b*sign (z 1))| ≤ b
    rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg h₀,show |sign (z 1)|=1 from outward_abs _,mul_one]
    exact mul_le_of_le_one_left hb h₁
  rw [smul_dotProduct,smul_eq_mul,hp,show t₀*L = c-e from div_mul_cancel₀ _ hl.ne',
    sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg he]

