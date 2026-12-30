module

public import PeakReview.Proofs.BalancedEnd

/-! Reversing order and sign puts the larger exterior gap first. -/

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

variable {T : Vec 4} {ρ : ℝ}

def arranged (v : Vec 4) :=
  v 2 ≤ v 1 ∧ v 3 ≤ v 2 ∧ v 2-v 3 ≤ v 0-v 1

theorem Diagonal.ordered (h : Diagonal s T ρ r q) (hq : 0 < q)
    (hs : 0 < total s + q) (hu : arranged (T*u)) : victory q s u := by
  let z := high q s u 0 1
  let Z := T*z
  let G := T 0*(total s+q)
  let K := Z 0-Z 1+2*(Z 1-Z 2)+(Z 2-Z 3)
  let C := Z 0-Z 1-(Z 2-Z 3)
  have hz : Z 0 = (T*u) 0+G := by
    simp only [Z,z,Pi.mul_apply,high_self,G,one_mul,mul_add]
  have hr (i : Fin 4) (hi : i ≠ 0) : Z i = (T*u) i := by
    simp only [Z,z,Pi.mul_apply,high_other hi]
  have hg : Gaps Z G K C := by
    refine ⟨mul_pos (h.positive _) hs,?_,?_,?_,rfl,rfl⟩
    · rw [hr 2 (by decide),hr 1 (by decide)];exact hu.1
    · rw [hr 3 (by decide),hr 2 (by decide)];exact hu.2.1
    unfold C
    rw [hz,hr 1 (by decide),hr 2 (by decide),hr 3 (by decide)]
    linarith [hu.2.2]
  exact high_win hq abs_one (h.balanced_middle hg hq)

theorem permuted (hq : 0 < q) (hs : 0 < total s + q) (u : Vec 4)
    (hd : ∀ e : Perm 4, ∃ ρ r, Diagonal (s ∘ e) (T ∘ e) ρ r q) : victory q s u := by
  have step (e : Perm 4) (a : ℝ) (ha : |a| = 1)
      (hu : arranged (fun i => a*(T*u) (e i))) : victory q s u := by
    obtain ⟨ρ,r,h⟩ := hd e
    apply reply_perm e ha
    apply h.ordered hq
    · unfold total
      simp only [Function.comp_apply,Equiv.sum_comp e s]
      exact hs
    simpa only [arranged,Pi.mul_apply,Function.comp_apply,mul_left_comm (T _)] using hu
  obtain ⟨e,he⟩ := decreasing (T*u)
  have h01 : (T*u) (e 1) ≤ (T*u) (e 0) := he (by decide : (0 : Fin 4) ≤ 1)
  have h12 : (T*u) (e 2) ≤ (T*u) (e 1) := he (by decide : (1 : Fin 4) ≤ 2)
  have h23 : (T*u) (e 3) ≤ (T*u) (e 2) := he (by decide : (2 : Fin 4) ≤ 3)
  rcases le_total ((T*u) (e 2)-(T*u) (e 3)) ((T*u) (e 0)-(T*u) (e 1)) with hh|hh
  · apply step e 1 abs_one
    simpa only [arranged,one_mul] using And.intro h12 (And.intro h23 hh)
  apply step (Fin.revPerm.trans e) (-1) (by norm_num)
  change -1*(T*u) (e 1) ≤ -1*(T*u) (e 2) ∧ -1*(T*u) (e 0) ≤ -1*(T*u) (e 1) ∧
    -1*(T*u) (e 1) - -1*(T*u) (e 0) ≤ -1*(T*u) (e 3) - -1*(T*u) (e 2)
  constructor
  · linarith
  constructor <;> linarith

