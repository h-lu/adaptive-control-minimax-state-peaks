module

public import PeakReview.Proofs.FourTrigger

/-! Subtraction along a distinguished generator preserves a common family of row differences. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

variable {X Y Q p w : Vec 4}

def band (S : Set (Vec 4)) (z : Vec 4) (r a : ℝ) :=
  {p ∈ S | |p ⬝ᵥ z - a| ≤ r}

def subtract (z Q p : Vec 4) := p - ((p ⬝ᵥ z) / (Q ⬝ᵥ z)) • Q

theorem subtract_dot (h : Q ⬝ᵥ z ≠ 0) (p : Vec 4) :
    subtract z Q p ⬝ᵥ z = 0 := by
  rw [subtract,sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ h,sub_self]

theorem adjust_eval (p z Q x : Vec 4) :
    subtract z Q p ⬝ᵥ x = p ⬝ᵥ (x - ((Q ⬝ᵥ x)/(Q ⬝ᵥ z)) • z) := by
  simp only [subtract,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
    smul_eq_mul]
  ring

theorem subtract_lin (a b : ℝ) (X Y z Q : Vec 4) :
    subtract z Q (a • X+b • Y) = a • subtract z Q X + b • subtract z Q Y := by
  simp only [subtract,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem trim_radius (ha : |a| ≤ b+r) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ∃ c : ℝ, |c| ≤ b ∧ |c-a| ≤ r := by
  rw [abs_le] at ha
  rcases le_total a (-b) with h|h
  · exact ⟨-b,by rw [abs_neg,abs_of_nonneg hb],by rw [abs_le];constructor <;> linarith⟩
  rcases le_total b a with h'|h'
  · exact ⟨b,(abs_of_nonneg hb).le,by rw [abs_le];constructor <;> linarith⟩
  exact ⟨a,abs_le.mpr ⟨h,h'⟩,by simpa using hr⟩

theorem retained_subtract {S : Set (Vec 4)} (hn : Q ⬝ᵥ z ≠ 0) (hr : 0 ≤ r)
    (h : ∀ b : ℝ, |b| ≤ 1 → p+b • Q ∈ S ∧ -p+b • Q ∈ S)
    (hp : |p ⬝ᵥ z| ≤ |Q ⬝ᵥ z|) (ha : |a| ≤ |Q ⬝ᵥ z| - |p ⬝ᵥ z| + r) :
    subtract z Q p ∈ halfDiff (band S z r a) := by
  obtain ⟨c,hc,hc'⟩ := trim_radius ha (sub_nonneg.mpr hp) hr
  have h₁ : |(c-p ⬝ᵥ z)/(Q ⬝ᵥ z)| ≤ 1 := by
    rw [abs_div,div_le_one (abs_pos.mpr hn)]
    linarith [abs_sub c (p ⬝ᵥ z)]
  have h₂ : |(c+p ⬝ᵥ z)/(Q ⬝ᵥ z)| ≤ 1 := by
    rw [abs_div,div_le_one (abs_pos.mpr hn)]
    linarith [abs_add_le c (p ⬝ᵥ z)]
  refine ⟨_,⟨(h _ h₁).1,?_⟩,_,⟨(h _ h₂).2,?_⟩,?_⟩
  · rw [add_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hn,add_sub_cancel]
    exact hc'
  · rw [add_dotProduct,neg_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hn]
    rw [show -(p ⬝ᵥ z)+(c+p ⬝ᵥ z) = c by ring]
    exact hc'
  ext i
  simp only [subtract,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.neg_apply,Pi.sub_apply]
  ring

theorem answer {S : Set (Vec 4)} {p : Vec 4}
    (h : ∀ b : ℝ, |b| ≤ 1 → b • p ∈ S) (hp : p ⬝ᵥ z ≠ 0) (hr : 0 ≤ r)
    (ha : |a| ≤ |p ⬝ᵥ z| + r) : (band S z r a).Nonempty := by
  obtain ⟨c,hc,hc'⟩ := trim_radius ha (abs_nonneg _) hr
  refine ⟨_,h (c/(p ⬝ᵥ z)) ?_,?_⟩
  · rwa [abs_div,div_le_one (abs_pos.mpr hp)]
  rwa [smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hp]

theorem respond {t : ℕ} {F : Rows 4} (w : Vec 4)
    (h : force q R t (r*q) (cut F z w r) (u+w)) : reply q R t r F z u := by
  exact ⟨u+w,by rwa [add_sub_cancel_left]⟩

