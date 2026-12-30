module

public import PeakReview.Proofs.MixUse

/-! A two-term estimate at the axis that never divides by a regressor coordinate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Cuts

variable {F G : Rows 2} {S T : Set Point} {q e h g m l r w : ℝ} {v f L : Point}

theorem project_pair (x : Point) (a b : ℝ) :
    planePair a b ⬝ᵥ x = a*x 0-b*x 1 := by
  simp [planePair,dotProduct,Fin.sum_univ_two];ring

theorem transverse (ha : 0 ≤ a) (hb : 0 ≤ b) (z : Point) :
    b*|z 1| ≤ a*|z 0|+|planePair a b ⬝ᵥ z| := by
  rw [project_pair,←abs_of_nonneg hb,←abs_mul,←abs_of_nonneg ha,←abs_mul,
    abs_of_nonneg ha,abs_of_nonneg hb]
  have he := abs_sub (a*z 0) (a*z 0-b*z 1)
  rwa [sub_sub_cancel] at he

theorem dual_eval (ha : 0 ≤ a) (hb : 0 ≤ b) (h : f ∈ sliced z 0 1 1 1) (v : Point) :
    let c := |b*f 0+a*f 1|
    c ≤ a+b ∧ c*|z 0| ≤ b+|planePair a b ⬝ᵥ z| ∧
      b*(f ⬝ᵥ v) ≤ c*|v 0|+|planePair a b ⬝ᵥ v| := by
  have hh (x : Point) : (b*f 0+a*f 1)*x 0 = b*(f ⬝ᵥ x)+f 1*(planePair a b ⬝ᵥ x) := by
    rw [project_pair,dotProduct,Fin.sum_univ_two];ring
  have hs (x : Point) : |f 1*(planePair a b ⬝ᵥ x)| ≤ |planePair a b ⬝ᵥ x| := by
    rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) h.2.1
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,add_comm a]
    exact add_le_add (mul_le_of_le_one_right hb h.1) (mul_le_of_le_one_right ha h.2.1)
  · rw [←abs_mul,hh]
    apply (abs_add_le _ _).trans
    rw [abs_mul b,abs_of_nonneg hb]
    exact add_le_add (mul_le_of_le_one_right hb (by simpa using h.2.2)) (hs z)
  rw [←abs_mul,hh]
  linarith only [le_abs_self (b*(f ⬝ᵥ v)+f 1*(planePair a b ⬝ᵥ v)),hs v,
    neg_le_abs (f 1*(planePair a b ⬝ᵥ v))]

theorem estimate (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hg : |planePair a b ⬝ᵥ z| ≤ 1)
    (hv : |v 0| ≤ 1+(1-a)*|z 0|+(1-b)*|z 1|-|planePair a b ⬝ᵥ z|)
    (hG : m ≤ supportAt v z 0 1 1 1) :
    let g := |planePair a b ⬝ᵥ z|
    let r := |planePair a b ⬝ᵥ v|
    b*m ≤ r+2-2*(1-b)*(1-g)+a*(-2*g+2*(1-b)+2*(1-b)*g/b) := by
  let g := |planePair a b ⬝ᵥ z|
  let A := 1-a+(1-b)*a/b
  let B := 1-g+(1-b)*g/b
  have ha' := ha.1
  have hb' := hb.1
  have hx := sub_nonneg.mpr hb.2
  have hA : 0 ≤ A := add_nonneg (sub_nonneg.mpr ha.2) (by positivity)
  have hB : 0 ≤ B := add_nonneg (sub_nonneg.mpr hg) (by unfold g;positivity)
  have ht := mul_le_mul_of_nonneg_left (transverse ha.1 hb.1.le z) hx
  have hlin : |v 0| ≤ A*|z 0|+B := by
    unfold A B g
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hv hb'.le,ht]
  have hn : (sliced z 0 1 1 1).Nonempty := ⟨0,by simp [sliced]⟩
  obtain ⟨p,hp,he⟩ := (Slab.cap_attained hn v).1
  change p ⬝ᵥ v = _ at he
  obtain ⟨h₁,h₂,h₃⟩ := dual_eval ha.1 hb.1.le hp v
  rw [he] at h₃
  dsimp only
  have hu := mul_le_mul_of_nonneg_left hlin (abs_nonneg (b*p 0+a*p 1))
  have hq := mul_le_mul_of_nonneg_left h₂ hA
  have hq' := mul_le_mul_of_nonneg_left h₁ hB
  have hi : A*(b+g)+B*(a+b)=2-2*(1-b)*(1-g)+a*(-2*g+2*(1-b)+2*(1-b)*g/b) := by
    unfold A B;field_simp;ring
  change b*m ≤ _ + _ - _ + _
  unfold g at hi
  linarith only [hu,hq,hq',hi,h₃,mul_le_mul_of_nonneg_left hG hb'.le]


theorem mixAxis : Claim.mixAxis := by
  intro d p hd hb g e h
  obtain ⟨ha,hb',_,hg,hr,_,_,hv,_,_,_,_,hG,hS,_⟩ := hd
  have he := estimate ha ⟨hb,hb'.2⟩ hg hv (hG.trans hS)
  dsimp only at he
  have hh := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ha.2)
  dsimp only [e,g] at h
  unfold mixGoal
  dsimp only
  linarith only [he,hh,h]

