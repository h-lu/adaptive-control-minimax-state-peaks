module

public import PeakReview.Proofs.Primitive

/-! Barycentric weight changes at the two endpoints of a homogeneous split. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Poly

variable {x y z : HVec n} {s : Simplex n} {w p q : Vec n} {i j k : Fin n} {a b : ℝ}

theorem two_terms (h : i ≠ j) (f g : Vec n)
    (he : ∀ k, k ≠ i → k ≠ j → f k = g k) (hs : f i + f j = g i + g j) :
    ∑ k, f k = ∑ k, g k := by
  have hi : i ∈ Finset.univ := Finset.mem_univ i
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
  rw [←Finset.add_sum_erase _ f hi,←Finset.add_sum_erase _ g hi,←Finset.add_sum_erase _ f hj,
    ←Finset.add_sum_erase _ g hj,←add_assoc,←add_assoc,hs]
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  obtain ⟨hk,hk'⟩ := Finset.mem_erase.mp hk
  exact he k (Finset.mem_erase.mp hk').1 hk

theorem replace (h : i ≠ j) (ha : 0 < a)
    (hx : realVec x = a • realVec (s i) + b • realVec (s j))
    (hw : ∀ k, 0 ≤ w k) (hp : ∀ l, p l = ∑ k, w k*(s k l:ℝ)) (hs : w i*b ≤ w j*a) :
    represents (Function.update s i x) p := by
  let u : Vec n := Function.update (Function.update w j (w j-w i/a*b)) i (w i/a)
  refine ⟨u,?_,?_⟩
  · intro k
    by_cases hi : k=i
    · simpa only [u,hi,Function.update_self] using div_nonneg (hw i) ha.le
    by_cases hj : k=j
    · subst k
      simp only [u,Function.update_of_ne h.symm,Function.update_self]
      rw [sub_nonneg,div_mul_eq_mul_div,div_le_iff₀ ha]
      exact hs
    simpa only [u,Function.update_of_ne hi,Function.update_of_ne hj] using hw k
  intro l
  have he := congrFun hx l
  simp only [realVec_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  rw [hp l]
  refine two_terms (i := i) (j := j) h _ _ ?_ ?_
  · intro k h₁ h₂
    simp only [u,Function.update_of_ne h₁,Function.update_of_ne h₂]
  simp only [u,Function.update_self,Function.update_of_ne h.symm,he]
  field_simp
  ring

theorem restore (h : i ≠ j) (ha : 0 < a) (hb : 0 < b)
    (hx : realVec x = a • realVec (s i) + b • realVec (s j)) :
    represents (Function.update s i x) p → represents s p := by
  rintro ⟨w,hw,hp⟩
  let u : Vec n := Function.update (Function.update w j (w j+w i*b)) i (w i*a)
  refine ⟨u,?_,?_⟩
  · intro k
    by_cases hi : k=i
    · simpa only [u,hi,Function.update_self] using mul_nonneg (hw i) ha.le
    by_cases hj : k=j
    · subst k
      simp only [u,Function.update_of_ne h.symm,Function.update_self]
      exact add_nonneg (hw _) (mul_nonneg (hw _) hb.le)
    simpa only [u,Function.update_of_ne hi,Function.update_of_ne hj] using hw k
  intro l
  have he := congrFun hx l
  simp only [realVec_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  rw [hp l]
  refine two_terms (i := i) (j := j) h _ _ ?_ ?_
  · intro k h₁ h₂
    simp only [u,Function.update_of_ne h₁,Function.update_of_ne h₂]
  simp only [u,Function.update_self,Function.update_of_ne h.symm,he]
  ring

