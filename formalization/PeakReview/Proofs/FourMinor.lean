module

public import PeakReview.Proofs.FourGame

/-! The first two and three minors for the four-coordinate attack. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

open Attack

def seq4 (s z v : Vec 4) (i : ℕ) : Vec 4 :=
  if i = 1 then s else if i = 2 then z else if i = 3 then v else 0

def area (s z : Vec 4) (i j : Fin 4) := z i*s j - s i*z j

def B (s z : Vec 4) := largest (seq4 s z 0) 2

theorem area_flip (s z : Vec 4) (i j : Fin 4) : area s z i j = -area s z j i :=
  by unfold area;ring
@[simp] theorem area_self (s z : Vec 4) (i : Fin 4) : area s z i i = 0 := by
  unfold area;ring
theorem area_abs (s z : Vec 4) (i j : Fin 4) : |area s z i j| = |area s z j i| := by
  rw [area_flip s z i j,abs_neg]

theorem area_minor (s z v : Vec 4) (e : Fin 2 → Fin 4) :
    minor (seq4 s z v) e = area s z (e 0) (e 1) := by
  rw [minor,Matrix.det_fin_two]
  rfl

theorem area_le (s z : Vec 4) (i j : Fin 4) : |area s z i j| ≤ B s z :=
  (congrArg (|·|) (area_minor s z 0 ![i,j])).symm.le.trans (minor_le _ _)

theorem area_max (s z : Vec 4) : ∃ i j, B s z = |area s z i j| := by
  obtain ⟨e,he⟩ := max_minor (seq4 s z 0) (by decide) 2
  exact ⟨e 0,e 1,he.trans (congrArg (|·|) (area_minor ..))⟩

theorem B_eq (s z v : Vec 4) : largest (seq4 s z v) 2 = B s z :=
  largest_congr (by intro i hi;interval_cases i <;> rfl)

theorem B_attain (hs : 0 < ‖s‖) (hb : 0 < B s z) :
    ∃ p ∈ flat s, p ⬝ᵥ z = B s z / ‖s‖ := by
  have h : largest (seq4 s z 0) 1 = ‖s‖ := largest_one _ (by decide)
  obtain ⟨p,hp,ho,he⟩ := Attack.normalized (seq4 s z 0) (by decide) (t := 1) (by rwa [h]) hb
  rw [h] at he
  exact ⟨p,⟨(norm_iff zero_le_one).mp hp,ho 1 le_rfl le_rfl⟩,he⟩

def cross4 (s z : Vec 4) (i k j : Fin 4) :=
  gradient (seq4 s z 0) (![i,k,j] : Fin 3 → Fin 4)

theorem cross4_new (s z : Vec 4) (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j) :
    cross4 s z i k j i = area s z k j ∧ cross4 s z i k j k = -area s z i j := by
  let e : Fin 3 → Fin 4 := ![i,k,j]
  have hi : Function.Injective e := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [e,hik,hij,hkj,hik.symm,hij.symm,hkj.symm]
  change gradient _ e (e 0) = _ ∧ gradient _ e (e 1) = _
  rw [grad_apply _ _ hi,grad_apply _ _ hi,cof,cof,area_minor,area_minor]
  constructor
  · rw [Fin.val_zero,pow_zero,one_mul];rfl
  rw [show (1:Fin 3).val=1 from rfl,pow_one,neg_one_mul];rfl

theorem cross4_det (s z v : Vec 4) (i k j : Fin 4) :
    cross4 s z i k j ⬝ᵥ v = minor (seq4 s z v) ![i,k,j] := by
  let e : Fin 3 → Fin 4 := ![i,k,j]
  have he : cross4 s z i k j = gradient (seq4 s z v) e :=
    grad_congr (by intro l hl;interval_cases l <;> rfl) e
  rw [he]
  exact grad_current (seq4 s z v) e

