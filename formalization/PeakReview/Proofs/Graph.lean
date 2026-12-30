module

public import PeakReview.Proofs.GameStack

/-! Finite epigraph and graph of the normalized value, with two arbitrary polynomial arguments. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Logic

open Attainable Attainable.QE

def powS (p : Poly) (n : ℕ) : Poly := (mulS p)^[n] (constS (1,0))

def above (n T : ℕ) (p q : Poly) : DNF := test n T p (mulS q (powS p n))

def graph (n T : ℕ) (p q : Poly) : DNF :=
  andD (ltD [] p) (andD (above n T p q)
    (allD (impD (above n T (shift 1 p) (varS 0)) (leD (shift 1 q) (varS 0)))))

@[fun_prop] theorem pr_powS : Primrec (fun t : Poly × ℕ => powS t.1 t.2) := by
  unfold powS;fun_prop
@[fun_prop] theorem pr_above :
    Primrec (fun t : ℕ × ℕ × Poly × Poly => above t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold above;fun_prop
@[fun_prop] theorem pr_graph :
    Primrec (fun t : ℕ × ℕ × Poly × Poly => graph t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold graph;fun_prop

@[simp] theorem val_pow (y : List ℝ) (p : Poly) (n : ℕ) :
    polyValue (powS p n) y = polyValue p y ^ n := by
  induction n with
  | zero => simp [powS,rat]
  | succ n ih =>
    rw [powS,Function.iterate_succ_apply',val_mul,pow_succ',←ih];rfl

theorem val_shift1 (x : ℝ) (y : List ℝ) (p : Poly) :
    polyValue (shift 1 p) (x::y) = polyValue p y :=
  val_shift (w := [x]) rfl y p

theorem V_finite (hn : 1 ≤ n) (T : ℕ) {D : ℝ} (h : 0 ≤ D) : V n T D ≠ ⊤ :=
  ne_top_of_le_ne_top (gamma_finite hn h) value_le_all

theorem sat_budget (hn : 1 ≤ n) (T : ℕ) {p : Poly} {y : List ℝ}
    (hp : 0 ≤ polyValue p y) (q : Poly) :
    Sat y (test n T p q) ↔ (V n T (polyValue p y)).toReal ≤ polyValue q y := by
  rw [sat_test]
  constructor
  · rintro ⟨_,hq,he⟩
    exact ENNReal.toReal_le_of_le_ofReal hq ((quantifiers n hn T _ _ hp hq).mpr he)
  intro he
  have hq := ENNReal.toReal_nonneg.trans he
  exact ⟨hp,hq,(quantifiers n hn T _ _ hp hq).mp
    ((ENNReal.ofReal_toReal (V_finite hn T hp)).symm.le.trans (ENNReal.ofReal_le_ofReal he))⟩

def val (n T : ℕ) (D : ℝ) := (V n T D).toReal / D^n

theorem sat_above (hn : 1 ≤ n) (T : ℕ) {p : Poly} {y : List ℝ}
    (hp : 0 < polyValue p y) (q : Poly) :
    Sat y (above n T p q) ↔ val n T (polyValue p y) ≤ polyValue q y := by
  rw [above,sat_budget hn T hp.le,val_mul,val_pow,val,div_le_iff₀ (pow_pos hp _)]

theorem sat_graph (hn : 1 ≤ n) (T : ℕ) (p q : Poly) (y : List ℝ) :
    Sat y (graph n T p q) ↔ 0 < polyValue p y ∧ polyValue q y = val n T (polyValue p y) := by
  rw [graph,sat_and,sat_lt,val_nil]
  apply and_congr_right
  intro hp
  rw [sat_and,sat_above hn T hp,sat_all]
  have h (x : ℝ) : 0 < polyValue (shift 1 p) (x::y) := by rwa [val_shift1]
  have hb (x : ℝ) : Sat (x::y) (above n T (shift 1 p) (varS 0)) ↔
      val n T (polyValue p y) ≤ x := by
    rw [sat_above hn T (h x),val_shift1,val_var];rfl
  simp only [sat_imp,sat_le,hb,val_shift1,val_var,List.getD_cons_zero]
  exact ⟨fun ⟨hl,hu⟩ => le_antisymm (hu _ le_rfl) hl,fun he => ⟨he.ge,fun _ hu => he.le.trans hu⟩⟩

