module

public import PeakReview.Proofs.FourSection
public import PeakReview.Proofs.ThreeSlack

/-! The balanced section of the four-cube is an octahedron. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Balanced

variable {K C P G H X Y t B : ℝ} {d p Z V : Vec 4}

def e₁ : Vec 4 := ![1,1,-1,-1]
def e₂ : Vec 4 := ![1,-1,1,-1]
def e₃ : Vec 4 := ![1,-1,-1,1]
def six : Finset (Vec 4) := {e₁,-e₁,e₂,-e₂,e₃,-e₃}

theorem six_cases {p : Vec 4} (hp : p ∈ six) :
    p=e₁ ∨ p= -e₁ ∨ p=e₂ ∨ p= -e₂ ∨ p=e₃ ∨ p= -e₃ := by
  simpa only [six,Finset.mem_insert,Finset.mem_singleton] using hp

theorem flat_one_convex : Convex ℝ (flat (1 : Vec 4)) := by
  have hb : Convex ℝ (box 4 1) := by rw [box_eq _ zero_le_one];exact convex_closedBall ..
  intro a ha b hb' c d hc hd he
  refine ⟨hb ha.1 hb'.1 hc hd he,?_⟩
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,ha.2,hb'.2,smul_zero,smul_zero,add_zero]

theorem six_in (p : Vec 4) (hp : p ∈ six) : p ∈ flat 1 := by
  have h1 : e₁ ∈ flat 1 :=
    ⟨by intro i;fin_cases i <;> norm_num [e₁],by norm_num [dotProduct,e₁,Fin.sum_univ_four]⟩
  have h2 : e₂ ∈ flat 1 :=
    ⟨by intro i;fin_cases i <;> norm_num [e₂],by norm_num [dotProduct,e₂,Fin.sum_univ_four]⟩
  have h3 : e₃ ∈ flat 1 :=
    ⟨by intro i;fin_cases i <;> norm_num [e₃],by norm_num [dotProduct,e₃,Fin.sum_univ_four]⟩
  rcases six_cases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1
  · exact flat_neg h1
  · exact h2
  · exact flat_neg h2
  · exact h3
  exact flat_neg h3

theorem octa_weights (hp : p ∈ flat 1) :
    ∃ a b c : ℝ, |a|+|b|+|c| ≤ 1 ∧ p = a • e₁+b • e₂+c • e₃ := by
  let a := (p 0+p 1)/2
  let b := (p 0+p 2)/2
  let c := (p 0+p 3)/2
  have h0 : p 0 + p 1 + p 2 + p 3 = 0 := by
    have h := hp.2
    rwa [dotProduct_comm,dot_one,Fin.sum_univ_four] at h
  have he : p = a • e₁ + b • e₂ + c • e₃ := by
    ext i;fin_cases i <;> norm_num [a,b,c,e₁,e₂,e₃] <;> linarith
  refine ⟨a,b,c,?_,he⟩
  have h (i) := abs_le.mp (hp.1 i)
  have h1 := h 0
  have h2 := h 1
  have h3 := h 2
  have h4 := h 3
  unfold a b c
  simp only [abs_eq_max_neg,←max_add_add_right,←max_add_add_left,max_le_iff]
  repeat' constructor
  all_goals linarith

theorem octa_hull : convexHull ℝ (six : Set (Vec 4)) = flat 1 := by
  refine Set.Subset.antisymm (convexHull_min (fun p hp => six_in p hp) flat_one_convex) ?_
  intro p hp
  obtain ⟨a,b,c,hh,rfl⟩ := octa_weights hp
  let Q := convexHull ℝ (six : Set (Vec 4))
  have hq : Convex ℝ Q := convex_convexHull _ _
  have h0 : 0 ∈ Q := by
    have h1 : e₁ ∈ Q := subset_convexHull _ _ (by simp [six])
    have h2 : -e₁ ∈ Q := subset_convexHull _ _ (by simp [six])
    simpa using hq (a := 1/2) (b := 1/2) h1 h2 (by norm_num) (by norm_num) (by norm_num)
  let w : Vec 4 := ![|a|,|b|,|c|,1-(|a|+|b|+|c|)]
  let f := ![outwardUnit a • e₁,outwardUnit b • e₂,outwardUnit c • e₃,(0 : Vec 4)]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i <;> simp [w,sub_nonneg,hh]
  have hw' : ∑ i, w i = 1 := by simp [Fin.sum_univ_four,w]
  have hf (i) (_ : i ∈ Finset.univ) : f i ∈ Q := by
    fin_cases i
    · change outwardUnit a • e₁ ∈ Q
      apply subset_convexHull
      unfold outwardUnit
      split <;> simp [six]
    · change outwardUnit b • e₂ ∈ Q
      apply subset_convexHull
      unfold outwardUnit
      split <;> simp [six]
    · change outwardUnit c • e₃ ∈ Q
      apply subset_convexHull
      unfold outwardUnit
      split <;> simp [six]
    exact h0
  have h (a : ℝ) : |a| * outwardUnit a = a := by
    rw [←outward_mul a,mul_comm (outwardUnit a),mul_assoc,←sq,←sq_abs,outward_abs,one_pow,mul_one]
  have ht := hq.sum_mem hw hw' hf
  simpa [Fin.sum_univ_four,w,f,smul_smul,h] using ht

