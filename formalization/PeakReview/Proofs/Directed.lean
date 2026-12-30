module

public import PeakReview.Proofs.CutWidth

/-! One common minimizing row gives signed separation bounds for every surviving row. -/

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

def sep (σ : ℝ) (p f : Point) := (σ/2) • (p-f)

theorem sep_dot (σ : ℝ) (p f x : Point) :
    sep σ p f ⬝ᵥ x = σ*((p ⬝ᵥ x)-(f ⬝ᵥ x))/2 := by
  rw [sep,smul_dotProduct,smul_eq_mul,sub_dotProduct];ring

theorem min_row (hf : good D F) (x : Point) (i) (s : ℝ) (hs : |s| = 1) :
    ∃ f ∈ F i, s*dev F i f x = -rad (evals (F i) x) ∧
      ∀ p ∈ F i, s*(f ⬝ᵥ x) ≤ s*(p ⬝ᵥ x) := by
  obtain ⟨hn,hc,_⟩ := hf i
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl|rfl
  · obtain ⟨f,hf,he⟩ := (eval_compact hc x).sInf_mem (eval_ne hn x)
    change f ⬝ᵥ x = _ at he
    refine ⟨f,hf,?_,fun p hp => ?_⟩
    · rw [dev,mid,rad,he];ring
    rw [he,one_mul,one_mul];exact (eval_bounds hc hp x).1
  obtain ⟨f,hf,he⟩ := (eval_compact hc x).sSup_mem (eval_ne hn x)
  change f ⬝ᵥ x = _ at he
  refine ⟨f,hf,?_,fun p hp => ?_⟩
  · rw [dev,mid,rad,he];ring
  rw [he,neg_one_mul,neg_one_mul,neg_le_neg_iff];exact (eval_bounds hc hp x).2

theorem noise_sign (h : |a-b|+r ≤ e) : |b|-e+r ≤ sign b*a := by
  have he : sign b*b = |b| := outward_mul _
  have hs : |sign b*(b-a)| = |a-b| := by
    rw [abs_mul,show |sign b|=1 from outward_abs _,one_mul,abs_sub_comm]
  linarith only [he,h,(le_abs_self _).trans_eq hs]

theorem separation (hf : good D F) (hp : pairIn (centeredCut F x y e i) p d) :
    let σ := sign (y i)
    let r := |d ⬝ᵥ x|
    ∃ f ∈ F i, (∀ a ∈ F i, σ*(f ⬝ᵥ x) ≤ σ*(a ⬝ᵥ x)) ∧
      |y i|-e+3*r/2 ≤ sep σ p f ⬝ᵥ x ∧
      ∀ u ∈ centeredCut F x y e i, |y i|-e+r ≤ sep σ u f ⬝ᵥ x := by
  let σ := sign (y i)
  obtain ⟨f,hf',he,hmin⟩ := min_row hf x i σ (outward_abs _)
  have hu := pair_limit hf hp
  have hy := noise_sign (cut_pair hp).2
  unfold dev at hy he
  dsimp only at *
  refine ⟨f,hf',hmin,?_,?_⟩
  · rw [sep_dot];linarith only [he,hu,hy]
  intro u h
  have hh := noise_sign ((add_zero _).le.trans h.2)
  rw [dev] at hh
  rw [sep_dot];linarith only [hh,hu,he]

theorem deviation (hf : good D F) (hp : pairIn (F i) p d) (ho : opposite (F i) x p u) :
    |dev F i p x| ≤ |(p-u) ⬝ᵥ x|/2 - |d ⬝ᵥ x|/2 := by
  have hh := pair_dev hf hp x
  obtain ⟨_,he⟩ := ho
  rw [dev,mid,rad] at hh
  rw [dev,sub_dotProduct]
  split at he
  next hm =>
    rw [abs_of_nonneg (sub_nonneg.mpr hm),mid]
    rw [mid] at hm
    linarith only [hh,le_abs_self (p ⬝ᵥ x-(sSup (evals (F i) x)+sInf (evals (F i) x))/2),
      he,le_abs_self (p ⬝ᵥ x-u ⬝ᵥ x)]
  next hm =>
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hm)),mid]
    linarith only [hh,neg_le_abs (p ⬝ᵥ x-(sSup (evals (F i) x)+sInf (evals (F i) x))/2),
      he,neg_le_abs (p ⬝ᵥ x-u ⬝ᵥ x)]

