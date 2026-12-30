module

public import PeakReview.Proofs.Saddle

/-! Eliminating each side of the saddle problem by an explicit sign choice. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Cap

variable {D : ℝ} {x : ℕ → Vec n} {t j : ℕ} {a : ℕ → ℝ} {d : Vec n}

def remainder (D : ℝ) (x : ℕ → Vec n) (t : ℕ) (a : ℕ → ℝ) :=
  x t - ∑ j ∈ available D x t, a j • x j

theorem pay_eq (D : ℝ) (x : ℕ → Vec n) (t : ℕ) (a : ℕ → ℝ) (d : Vec n) :
    pay D x t a d =
      d ⬝ᵥ remainder D x t a + ∑ j ∈ available D x t, |a j| := by
  simp only [pay,remainder,dotProduct_sub,dotProduct_sum,dotProduct_smul,smul_eq_mul,
    Finset.sum_sub_distrib]
  ring

theorem cost_eq (D : ℝ) (x : ℕ → Vec n) (t : ℕ) (a : ℕ → ℝ) :
    capCost D x t a =
    D * (∑ i, |remainder D x t a i|) + ∑ j ∈ available D x t, |a j| := by
  simp only [remainder,capCost,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem eval_le_cost (hd : d ∈ box n D) (x : ℕ → Vec n) (t : ℕ) (a : ℕ → ℝ) :
    pay D x t a d ≤ capCost D x t a := by
  rw [pay_eq,cost_eq,Finset.mul_sum]
  apply add_le_add _ le_rfl
  exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)))

theorem cost_attained (hD : 0 < D) (x : ℕ → Vec n) (t : ℕ) (a : ℕ → ℝ) :
    ∃ d ∈ box n D, pay D x t a d = capCost D x t a := by
  let z := remainder D x t a
  refine ⟨fun i => D * outwardUnit (z i),fun i => by simp [abs_mul,abs_of_pos hD],?_⟩
  rw [pay_eq,cost_eq,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    (mul_assoc _ _ _).trans (congrArg (D*·) (outward_mul (z i)))

theorem penalty_le {u b c : ℝ} (h : |u| ≤ b) :
    -(b * max (|c|-1) 0) ≤ |u| - u*c := by
  have hc : u*c ≤ |u| * |c| := (le_abs_self _).trans_eq (abs_mul _ _)
  have hb := mul_le_mul (le_max_left (|c|-1) 0) h
    (abs_nonneg _) (le_max_right _ _)
  linarith

theorem penalty_sharp {b : ℝ} (hb : 0 ≤ b) (c : ℝ) :
    ∃ u : ℝ, |u| ≤ b ∧ |u| - u*c = -(b * max (|c|-1) 0) := by
  rcases le_total (|c|-1) 0 with h|h
  · exact ⟨0,by simpa,by simp [max_eq_right h]⟩
  refine ⟨b * outwardUnit c,by simp [abs_mul,abs_of_nonneg hb],?_⟩
  rw [abs_mul,outward_abs,abs_of_nonneg hb,mul_assoc,outward_mul,max_eq_left h];ring

theorem dual_le_eval (ha : capOk D x t a) (d : Vec n) :
    capDual D x t d ≤ pay D x t a d := by
  rw [capDual,pay,sub_eq_add_neg,←Finset.sum_neg_distrib]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j hj => penalty_le (ha.2 j hj))

theorem dual_attained (hD : 0 < D) (x : ℕ → Vec n) (t : ℕ) (d : Vec n) :
    ∃ a, capOk D x t a ∧ pay D x t a d = capDual D x t d := by
  choose u hu he using fun j => penalty_sharp (bound_pos hD n t j).le (d ⬝ᵥ x j)
  refine ⟨fun j => if j ∈ available D x t then u j else 0,
    ⟨fun j hj => ite_eq_right hj,fun j hj => by simpa [hj] using hu j⟩,?_⟩
  rw [capDual,pay,sub_eq_add_neg,←Finset.sum_neg_distrib]
  exact congrArg (_+·) (Finset.sum_congr rfl fun j hj => by simpa [hj] using he j)

end Cap

open Cap in
theorem capDuality : Claim.capDuality := by
  intro n _ D hD x t
  obtain ⟨a,ha,d,hd,hs⟩ := saddle hD x t
  obtain ⟨e,he,hc⟩ := cost_attained hD x t a
  obtain ⟨b,hb,hf⟩ := dual_attained hD x t d
  have h1 : capCost D x t a ≤ capDual D x t d := by
    rw [←hc,←hf]
    exact hs b hb e he
  have h2 : ∀ c, capOk D x t c → ∀ f ∈ box n D, capDual D x t f ≤ capCost D x t c :=
    fun c hc f hf => (dual_le_eval hc f).trans (eval_le_cost hf x t c)
  have hm : ∃ a, minimizesCap D x t a :=
    ⟨a,ha,fun c hc => h1.trans (h2 c hc d hd)⟩
  have ht : minimizesCap D x t (takeCap D x t) := by
    rw [takeCap,dite_eq_left hm]
    exact hm.choose_spec
  refine ⟨ht,⟨d,hd,le_antisymm ((ht.2 a ha).trans h1) (h2 _ ht.1 d hd)⟩,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact h2 _ ht.1 f hf

