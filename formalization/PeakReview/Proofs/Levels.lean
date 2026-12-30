module

public import PeakReview.Proofs.Bivariate
public import PeakReview.Proofs.Fixed

/-! Eventual truth of every real level test yields convergence by order completeness. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Logic

open Attainable Attainable.QE

theorem for_list {α β : Type*} {l : Filter β} {g : List α} {p : α → β → Prop}
    (h : ∀ t ∈ g, ∀ᶠ x in l, p t x) : ∀ᶠ x in l, ∀ t ∈ g, p t x :=
  (eventually_all_finite g.finite_toSet).mpr h

theorem constancy (d : DNF) (y : List ℝ) :
    (∀ᶠ x : ℝ in atTop, Sat (x::y) d) ∨ (∀ᶠ x : ℝ in atTop, ¬ Sat (x::y) d) := by
  let s := fun p => (topSign (readU y (liftU p)) : ℤ)
  have he : ∀ᶠ x : ℝ in atTop, ∀ g ∈ d, ∀ t ∈ g,
      (SignType.sign (polyValue t.1 (x::y)) : ℤ) = s t.1 := by
    apply for_list
    intro g _
    apply for_list
    intro t _
    filter_upwards [eventually_top (readU y (liftU t.1))] with x h
    rw [eval_lift] at h
    rw [h]
  by_cases h : ∃ g ∈ d, checks g s
  · obtain ⟨g,hg,ha⟩ := h
    exact .inl (he.mono fun x hx => ⟨g,hg,fun t ht => (hx g hg t ht).trans (ha t ht)⟩)
  refine .inr (he.mono ?_)
  rintro x hx ⟨g,hg,ha⟩
  exact h ⟨g,hg,fun t ht => (hx g hg t ht).symm.trans (ha t ht)⟩

theorem level (hn : 1 ≤ n) (T : ℕ) (q : ℝ) :
    (∀ᶠ x : ℝ in atTop, q ≤ val n T x) ∨ (∀ᶠ x : ℝ in atTop, val n T x < q) := by
  let d := exD (andD (graph n T (varS 1) (varS 0)) (leD (varS 2) (varS 0)))
  have h (x : ℝ) (hx : 0 < x) : Sat [x,q] d ↔ q ≤ val n T x := by
    simp only [d,sat_ex,sat_and,sat_graph hn,sat_le,val_var,List.getD_cons_zero,
      List.getD_cons_succ,hx,true_and,exists_eq_left]
  rcases constancy d [q] with he|he
  · exact .inl ((he.and (eventually_gt_atTop 0)).mono fun x hx => (h x hx.2).mp hx.1)
  exact .inr ((he.and (eventually_gt_atTop 0)).mono fun x hx =>
    lt_of_not_ge (mt (h x hx.2).mpr hx.1))

theorem bounded (hn : 1 ≤ n) (T : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    |val n T x| ≤ poly n 1 := by
  have hx' := zero_lt_one.trans_le hx
  rw [val,abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (pow_nonneg hx'.le _)),
    div_le_iff₀ (pow_pos hx' _)]
  have hh : V n T x ≤ ENNReal.ofReal (poly n x) :=
    value_le_all.trans ((allValue_le_cost _).trans (poly_peak hn hx'.le (.inl rfl)))
  exact (ENNReal.toReal_le_of_le_ofReal (zero_le_one.trans (poly_ge _ hx'.le)) hh).trans
    (poly_order _ hx)

theorem tameLevels : Claim.tameLevels := by
  intro n hn
  have hn' : 1 ≤ n := by omega
  exact ⟨⟨_,bounded hn' _⟩,fun q => level hn' _ q⟩

theorem value_limit (hn : 1 ≤ n) (T : ℕ) :
    ∃ c : ℝ, Tendsto (val n T) atTop (𝓝 c) := by
  let S := {q : ℝ | ∀ᶠ x : ℝ in atTop, q ≤ val n T x}
  have h₀ : S.Nonempty := by
    refine ⟨0,?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg hx _)
  have hb : BddAbove S := by
    refine ⟨poly n 1,?_⟩
    intro q hq
    obtain ⟨x,hx,hx'⟩ := (Filter.Eventually.and hq (eventually_ge_atTop 1)).exists
    exact hx.trans ((le_abs_self _).trans (bounded hn T x hx'))
  refine ⟨sSup S,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨q,hq,h⟩ := exists_lt_of_lt_csSup h₀ ha
    exact Filter.Eventually.mono hq fun x hx => h.trans_le hx
  intro b hb'
  exact (level hn T b).resolve_left fun h => hb'.not_ge (le_csSup hb h)

