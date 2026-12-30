module

public import PeakReview.Proofs.FirstEvent

/-! The invariant for every actual step following the first correction. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D : ℝ} {x y z : Point} {i j : Fin 2} {K : Policy 2}

namespace Fire

open Store Coeff

variable {A : Plant 2} {w : Noise 2} {r u : Tape} {k l t : ℕ} {b : Bool}

theorem Coupled.maintained (h : Coupled r u) (hc : control r) (he : r.first t i) (hk : t < k) :
    Maintained u.D (u.F k) (u.x k) i := by
  obtain ⟨hu,hf,hx⟩ := h.first he
  have hp := h.prefix hc he.2
  induction k,hk using Nat.le_induction with
  | base =>
    rw [←h.eqD,hf,hx]
    let p : Trial := ⟨r,t,i⟩
    have ha : Active p := ⟨hp,he.1.1,he.1.2⟩
    refine ha.initial ?_
    rcases hc t i hp with hn|hn
    · exact hn.trans (div_nonneg ha.d.a0 (by norm_num))
    exact hn.2
  | succ k hk ih =>
    exact ih.next hu.1.1 (h.eqD ▸ hp.maxD) (h.band k (change_after hu.1 hk))

theorem Coupled.later (h : Coupled r u) (hc : control r) (he : r.first t i) (hk : t < k) :
    u.later k i :=
  let h' := h.maintained hc he hk
  ⟨h'.norm,h'.other_mag,h'.safe⟩

theorem first_of_noisy (hq : ¬quiet r t) : ∃ l < t, ∃ i, r.first l i := by
  have hn : ∃ k, k < t ∧ ∃ i, r.event k i := by
    by_contra! h
    exact hq h
  obtain ⟨hl,i,hi⟩ := Nat.find_spec hn
  exact ⟨_,hl,i,hi,fun k hk j he => Nat.find_min hn hk ⟨hk.trans hl,j,he⟩⟩

theorem Coupled.norm (h : Coupled r u) (hc : control r) (t : ℕ) : ‖u.x t‖ ≤ P u.D := by
  by_cases hq : quiet r t
  · rw [←((h.prefix_eq hq).2 t le_rfl).1,←h.eqD]
    exact (h.prefix hc hq).norm (Nat.le_succ _)
  obtain ⟨_,hk,_,he⟩ := first_of_noisy hq
  exact (h.later hc he hk).1

theorem Coupled.plain (h : Coupled r u) (hc : control r) (hd : r.D ≤ threshold) (t : ℕ) :
    ‖r.x t‖ ≤ P r.D :=
  (h.prefix hc (t := t) (fun _ _ _ he => hd.not_gt he.1)).norm (Nat.le_succ _)

theorem changes_once (r : Tape) :
    {p : ℕ × Fin 2 | change r p.1 p.2 ≠ 0}.Subsingleton := by
  have hf : ∀ t i, change r t i ≠ 0 → r.first t i := by
    intro t i he
    unfold change at he
    split at he
    next h => exact h.symm
    exact (he rfl).elim
  rintro ⟨k,i⟩ hi ⟨l,j⟩ hj
  have ha := hf k i hi
  have hb := hf l j hj
  have hkl : k = l := le_antisymm (le_of_not_gt fun h => ha.2 _ h _ hb.1)
    (le_of_not_gt fun h => hb.2 _ h _ ha.1)
  subst l
  exact Prod.ext rfl (event_unique ha.1 hb.1)

theorem differences_once (ha : fits (prior 2 D) A) (hw : legal w) :
    (differences D (corrected D) A w).Subsingleton := by
  suffices hs : differences D (corrected D) A w ⊆
      {p : ℕ × Fin 2 | change (fullTape D (corrected D) A w) p.1 p.2 ≠ 0} from
    fun _ hx _ hy => changes_once _ (hs hx) (hs hy)
  rintro ⟨t,i⟩ hi
  change command (corrected D) A w t i ≠ coefficients (info D (corrected D) A w t)
    (state (corrected D) A w 0 t) i at hi
  intro he
  rw [show command (corrected D) A w t = _ from full_change ha hw t,Pi.sub_apply,
    show change (fullTape D (corrected D) A w) t i = 0 from he,sub_zero] at hi
  exact hi rfl

