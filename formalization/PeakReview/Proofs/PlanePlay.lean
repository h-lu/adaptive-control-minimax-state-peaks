module

public import PeakReview.Proofs.FirstPair

/-! Realization of the three-step attack for an arbitrary history law. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

def reaches (D : ℝ) (K : Policy 2) (t : ℕ) (R : ℝ) :=
  ∃ (A : Plant 2) (w : Noise 2), fits (prior 2 D) A ∧ legal w ∧ R ≤ ‖state K A w 0 t‖

theorem reach_pair {h : List Point} (hh : h.head? = some 0)
    (hf : populated (rowsAt (prior 2 D) K h)) (hd : d ∈ halfDiff (rowsAt (prior 2 D) K h i)) :
    reaches D K h.length (1+|d ⬝ᵥ lastState h|) := by
  obtain ⟨a,ha,hb⟩ := Lower.choice_row hd (lastState h) (K h)
  obtain ⟨A,w,hA,hw,he⟩ := row_replay hh hf ha
  exact ⟨A,w,hA,hw,(add_le_add_right hb 1).trans he⟩

theorem reaches.mono {k : ℕ} (h : reaches D K k R) (hb : b ≤ R) : reaches D K k b := by
  obtain ⟨A,w,hA,hw,he⟩ := h
  exact ⟨A,w,hA,hw,hb.trans he⟩

theorem step_two (hD : 0 ≤ D) (hx : ‖x-K [0]‖ ≤ 1) (i : Fin 2) :
    reaches D K 2 (radius D |x i| |x (other i)|) := by
  let d := D • outer x
  have hf : populated (rowsAt (prior 2 D) K [0,x]) := by
    rw [first_rows hx];exact pop_of_good (prior_good _ hD)
  have hd : d ∈ halfDiff (rowsAt (prior 2 D) K [0,x] i) := by
    rw [first_rows hx]
    have hh := full D (outer x) hD (fun _ => outward_abs _)
    exact Lower.half_symm hh (fun j => by rw [Pi.neg_apply,abs_neg];exact hh j)
  apply (reach_pair rfl hf hd).mono
  change _ ≤ 1+|d ⬝ᵥ x|
  rw [show d = _ from rfl,smul_dotProduct,smul_eq_mul,dot i]
  simp only [outer,outward_mul]
  exact add_le_add_right (le_abs_self _) _

theorem step_three (hD : 0 < D) (hx : ‖x-K [0]‖ ≤ 1) (i : Fin 2)
    (ha : suitable D |x i| |x (other i)| a) :
    reaches D K 3 (1+D*F D |x i| |x (other i)| a) := by
  let e := outer x
  let d := diff D a i e
  let u := K [0,x]
  let σ := outwardUnit (d ⬝ᵥ u)
  let y := obs D |x i| |x (other i)| a σ i e
  have he (j) : |e j| = 1 := outward_abs _
  obtain ⟨hp,hp₁,hp₂⟩ := alternatives hD.le he (i := i) (x := x)
    (outward_mul _) (outward_mul _) ha.1 (show |σ|=1 from outward_abs _)
  have hf : populated (rowsAt (prior 2 D) K [0,x,u+y]) := by rw [second_rows D hx];exact hp
  have hd : d ∈ halfDiff (rowsAt (prior 2 D) K [0,x,u+y] i) := by
    rw [second_rows D hx];exact Lower.half_pair hp₁ hp₂
  apply (reach_pair rfl hf hd).mono
  change _ ≤ 1+|d ⬝ᵥ (u+y)|
  have hp' : 0 ≤ F D |x i| |x (other i)| a := by linarith [ha.2.1]
  rw [dotProduct_add,show d ⬝ᵥ y = σ*(D*F D |x i| |x (other i)| a) from diff_obs he _ _ _ _ _ _,
    outward_add _ (mul_nonneg hD.le hp')]
  linarith [abs_nonneg (d ⬝ᵥ u)]

