module

public import Statement
public import Mathlib.Analysis.Convex.Join

/-! Central sections by joining the upper and lower parts of a symmetric hull. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sections

variable {Q : Set (Vec n)} {l : Vec n →ₗ[ℝ] ℝ} {t : ℝ} {x : Vec n}

theorem section_join (hq : Convex ℝ Q) (hs : ∀ v ∈ Q, -v ∈ Q) (ht : t ≠ 0)
    (hx : l x = 0)
    (ha : x ∈ convexJoin ℝ (Q ∩ {p | |t| ≤ l p}) (Q ∩ {q | l q ≤ -|t|})) :
    x ∈ halfDiff (levelSet Q l t) := by
  obtain ⟨p,⟨hp,hp'⟩,q,⟨hr,hr'⟩,a,b,_,_,h1,he⟩ := mem_convexJoin.mp ha
  change |t| ≤ l p at hp'
  change l q ≤ -|t| at hr'
  have hv : a*l p + b*l q = 0 := by
    rw [←he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hx
    exact hx
  have hd : 0 < l p - l q := by linarith [abs_pos.mpr ht]
  let u := t/(l p - l q)
  have hu : u * (l p - l q) = t := div_mul_cancel₀ t hd.ne'
  have hx1 : a*(l p-l q) = -l q := by linear_combination hv - l q * h1
  have hx2 : b*(l p-l q) = l p := by linear_combination l p * h1 - hv
  have shift (c : ℝ) (hs : |c * (l p-l q)| ≤ |t|) :
      x + c • (p-q) ∈ levelSet Q l (c * (l p-l q)) := by
    constructor
    · rw [←he,show a • p + b • q + c • (p-q) = (a+c) • p + (b-c) • q by module]
      apply hq hp hr _ _ (by linarith)
      · apply nonneg_of_mul_nonneg_left _ hd
        rw [add_mul,hx1];linarith [(abs_le.mp hs).1]
      · apply nonneg_of_mul_nonneg_left _ hd
        rw [sub_mul,hx2];linarith [(abs_le.mp hs).2]
    rw [map_add,hx,map_smul,map_sub,smul_eq_mul,zero_add]
  have hy := shift u (by rw [hu])
  have hz := shift (-u) (by rw [neg_mul,abs_neg,hu])
  rw [hu] at hy
  rw [neg_mul,hu] at hz
  exact ⟨_,hy,-_,⟨hs _ hz.1,by rw [map_neg,hz.2,neg_neg]⟩,by module⟩

end Sections

theorem offCenter : Claim.offCenter := by
  intro n V₀ l t Q hs hv
  have hq : Convex ℝ Q := convex_convexHull _ _
  ext x
  constructor
  · rintro ⟨p,⟨hp,he⟩,q,⟨hr,he'⟩,rfl⟩
    constructor
    · rw [sub_eq_add_neg,smul_add]
      exact hq hp (hs q hr) (by norm_num) (by norm_num) (by norm_num)
    rw [map_smul,map_sub,he,he',sub_self,smul_zero]
  rintro ⟨hx,hx'⟩
  by_cases ht : t = 0
  · subst t
    exact ⟨x,⟨hx,hx'⟩,-x,⟨hs _ hx,by simp [hx']⟩,by module⟩
  let P := Q ∩ {p | |t| ≤ l p}
  let N := Q ∩ {q | l q ≤ -|t|}
  have hp : Convex ℝ P := hq.inter (convex_halfSpace_ge l.isLinear _)
  have hr : Convex ℝ N := hq.inter (convex_halfSpace_le l.isLinear _)
  have h0 (v) (h : v ∈ V₀) : v ∈ P ∨ v ∈ N := by
    have hv' : v ∈ Q := subset_convexHull ℝ (V₀ : Set (Vec n)) h
    rcases le_abs.mp (hv v h) with h1|h1
    · exact Or.inl ⟨hv',h1⟩
    exact Or.inr ⟨hv',show l v ≤ -|t| by linarith⟩
  obtain ⟨v,hv'⟩ := (convexHull_nonempty_iff (𝕜 := ℝ) (s := (V₀ : Set (Vec n)))).mp ⟨x,hx⟩
  have h1 : P.Nonempty ∧ N.Nonempty := by
    rcases h0 v hv' with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact ⟨⟨v,ha,hb⟩,⟨-v,hs _ ha,show l (-v) ≤ -|t| by rw [map_neg];exact neg_le_neg hb⟩⟩
    · exact ⟨⟨-v,hs _ ha,show |t| ≤ l (-v) by rw [map_neg];exact le_neg.mpr hb⟩,⟨v,ha,hb⟩⟩
  apply Sections.section_join hq hs ht hx'
  apply convexHull_min _ (hp.convexJoin hr) hx
  intro u hu
  exact (h0 u hu).elim (fun h => subset_convexJoin_left h1.2 h)
    (fun h => subset_convexJoin_right h1.1 h)

