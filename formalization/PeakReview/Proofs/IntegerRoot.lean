module

public import PeakReview.Proofs.LimitTest

/-! An isolated sign condition supplies an integer polynomial in one variable. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Logic

open Attainable Attainable.QE

open Polynomial

def restrictB (b : Bivariate) : ℤ[X] :=
  (b.map fun t => C t.1 * X^t.2.1 * (0 : ℤ[X])^t.2.2).sum

theorem restrict_eval (b : Bivariate) (x : ℝ) :
    aeval x (restrictB b) = evaluate b x 0 := by
  induction b with
  | nil => simp [restrictB,evaluate]
  | cons t b ih =>
    rw [eval_cons,restrictB,List.map_cons,List.sum_cons,←restrictB,map_add,ih]
    simp

theorem pad_zero (p : Poly) (x : ℝ) : polyValue p [x,0] = polyValue p [x] := by
  have he : (fun i => [x,0].getD i 0) = fun i => [x].getD i 0 := by
    funext i
    rcases i with _|_|i <;> simp
  simp only [polyValue,he]

theorem restrict_zero (p : Poly) (x : ℝ) :
    aeval x (restrictB (clearB p).2) = 0 ↔ polyValue p [x] = 0 := by
  rw [restrict_eval,eval_clearB,pad_zero,mul_eq_zero]
  exact or_iff_right (by exact_mod_cast (clear_pos p).ne')

theorem limit_poly (hn : 1 ≤ n) (T : ℕ) {c : ℝ} (hc : Tendsto (val n T) atTop (𝓝 c)) :
    ∃ p : ℤ[X], (∃ x : ℝ, aeval x p ≠ 0) ∧ aeval c p = 0 := by
  have he (x : ℝ) : Sat [x] (limitD n T) ↔ x = c := by
    rw [sat_limit hn]
    exact ⟨fun hx => tendsto_nhds_unique hx hc,fun h => h.symm ▸ hc⟩
  obtain ⟨p,⟨x,hx⟩,hp⟩ := singleton_atom _ _ he
  exact ⟨_,⟨x,mt (restrict_zero p x).mp hx⟩,(restrict_zero p c).mpr hp⟩

@[simp] theorem horner_nil (x : ℝ) : horner [] x = 0 := rfl
@[simp] theorem horner_cons (z : ℤ) (l : List ℤ) (x : ℝ) :
    horner (z::l) x = z + x * horner l x := rfl

theorem horner_form (p : ℤ[X]) : ∃ l : List ℤ, ∀ x : ℝ, horner l x = aeval x p := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨[],fun x => by simp⟩
  | MC p a _ _ ih =>
    obtain ⟨l,hl⟩ := ih
    cases l with
    | nil =>
      refine ⟨[a],fun x => ?_⟩
      rw [map_add,←hl]
      simp
    | cons b l =>
      refine ⟨(b+a)::l,fun x => ?_⟩
      rw [map_add,←hl,horner_cons,horner_cons,aeval_C,Int.cast_add]
      simp only [algebraMap_int_eq,Int.coe_castRingHom]
      ring
  | MX p _ ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨0::l,fun x => by simp [hl,mul_comm]⟩

theorem algebraic_limit (hn : 1 ≤ n) (T : ℕ) {c : ℝ} (hc : Tendsto (val n T) atTop (𝓝 c)) :
    IsAlgebraic ℚ c := by
  obtain ⟨p,⟨x,hx⟩,hp⟩ := limit_poly hn T hc
  have h : IsAlgebraic ℤ c := ⟨p,fun he => hx (by rw [he,map_zero]),hp⟩
  exact h.extendScalars (by simp [Function.Injective])

