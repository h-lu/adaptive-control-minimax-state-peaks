module

public import PeakReview.Proofs.PivotDomain

/-! Separate affinity gives a negative corner of the six-entry rectangle. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Pivot

open Scalar Scalar.Pair

variable {d : Pair} {c : PivotCase} {side : ℤ} {ep : EndCase} {p k a b r u : ℝ}

def pm (v : Bool) : ℤ := if v then 1 else -1
def covers (g : ℤ → ℝ) (x : ℝ) := g (-1) ≤ x ∧ x ≤ g 1

theorem endpoint {g : ℤ → ℝ} {x : ℝ} (h : covers g x) (F : ℝ → ℝ) (hx : F x < 0)
    (ha : ∀ a b, (b-a)*F x = (b-x)*F a + (x-a)*F b) : ∃ v : Bool, F (g (pm v)) < 0 := by
  rcases h.1.eq_or_lt with he|he
  · exact ⟨false,by rw [pm,ite_eq_right (by decide),he];exact hx⟩
  rcases h.2.eq_or_lt with he'|he'
  · exact ⟨true,by rw [pm,ite_eq_left rfl,←he'];exact hx⟩
  by_contra! hn
  have hh := mul_neg_of_pos_of_neg (sub_pos.mpr (he.trans he')) hx
  rw [ha] at hh
  exact hh.not_ge (add_nonneg (mul_nonneg (sub_nonneg.mpr he'.le) (hn false))
    (mul_nonneg (sub_nonneg.mpr he.le) (hn true)))

theorem corners {h m e f w y l j t : ℝ} {H M E F W Y : ℤ → ℝ}
    (hn : scalar a b r u l j t p k h m e f w y < 0)
    (hh : covers H h) (hm : covers M m) (he : covers E e)
    (hf : covers F f) (hw : covers W w) (hy : covers Y y) :
    ∃ h m e f w y : Bool, scalar a b r u l j t p k
      (H (pm h)) (M (pm m)) (E (pm e)) (F (pm f)) (W (pm w)) (Y (pm y)) < 0 := by
  obtain ⟨i,h₁⟩ := endpoint hh (fun x => scalar a b r u l j t p k x m e f w y) hn
    (by intro v z;unfold scalar;ring)
  obtain ⟨i',h₂⟩ := endpoint hm (fun x => scalar a b r u l j t p k (H (pm i)) x e f w y) h₁
    (by intro v z;unfold scalar;ring)
  obtain ⟨o,h₃⟩ := endpoint he (fun x => scalar a b r u l j t p k
    (H (pm i)) (M (pm i')) x f w y) h₂ (by intro v z;unfold scalar;ring)
  obtain ⟨o',h₄⟩ := endpoint hf (fun x => scalar a b r u l j t p k
    (H (pm i)) (M (pm i')) (E (pm o)) x w y) h₃ (by intro v z;unfold scalar;ring)
  obtain ⟨v,h₅⟩ := endpoint hw (fun x => scalar a b r u l j t p k
    (H (pm i)) (M (pm i')) (E (pm o)) (F (pm o')) x y) h₄ (by intro v z;unfold scalar;ring)
  obtain ⟨v',h₆⟩ := endpoint hy (fun x => scalar a b r u l j t p k
    (H (pm i)) (M (pm i')) (E (pm o)) (F (pm o')) (W (pm v)) x) h₅
    (by intro v z;unfold scalar;ring)
  exact ⟨i,i',o,o',v,v',h₆⟩

