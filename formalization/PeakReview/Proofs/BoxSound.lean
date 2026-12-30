module

public import PeakReview.Proofs.LowLocal
public import PeakReview.Proofs.HighLocal
public import PeakReview.Proofs.Tree

/-! A continuous counterexample forces failure of its particular rational root. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Boxes

theorem ordered_of_mem {c : QBox n} {x : Vec n} (h : inQ c x) : underBox c c := by
  intro i
  exact ⟨le_rfl,Rat.cast_le.mp ((h i).1.trans (h i).2),le_rfl⟩

theorem rejected {α : Type} (root : QBox (n+1)) (x : Vec (n+1))
    (step : QBox (n+1) → Decision (QBox (n+1)))
    (leaf : QBox (n+1) → Option α) (w : Fin (n+1) → ℚ)
    (eq : ∀ c, step c = if (leaf c).isSome then .close else qSplit w c)
    (hx : inQ root x)
    (hl : ∀ c, underBox root c → inQ c x → ∀ a, leaf c ≠ some a)
    (k : ℕ) : verifyTree step k root = false := by
  let bad := fun c => underBox root c ∧ inQ c x
  have hc : conserves step bad := by
    rintro c ⟨hu,hh⟩
    have he : ¬(leaf c).isSome := fun hb =>
      let ⟨_,ha⟩ := Option.isSome_iff_exists.mp hb
      hl c hu hh _ ha
    rw [eq,ite_eq_right he]
    cases hs : qSplit w c with
    | close => unfold qSplit at hs;dsimp only at hs;split at hs <;> contradiction
    | fail => trivial
    | branch l r =>
      obtain ⟨hl,hr,he⟩ := rationalSplit n w c l r (ordered_of_mem hh) hs
      exact ((he x).mp hh).imp (fun h => ⟨under_trans hu hl,h⟩)
        (fun h => ⟨under_trans hu hr,h⟩)
  exact Bool.eq_false_iff.mpr fun he =>
    Check.treeSound _ _ _ hc k root he ⟨ordered_of_mem hx,hx⟩

end Boxes

namespace Plane.Coeff

theorem high_rejected {p : Trial} (h : p.ready) (hp : p.high) (he : 0 < p.excess) (k : ℕ) :
    verifyTree highNode k highRoot = false :=
  Boxes.rejected highRoot (highPoint p) highNode highLeaf ![6,7,3,2] (fun _ => rfl)
    (highEntry p h hp)
    (fun c hu hx a ha => he.not_ge (High.highLocal c a hu ha p h hp hx)) k

theorem low_rejected {p : Trial} {ext : Bool} (h : lowCase ext p) (he : 0 < p.excess)
    (hr : ¬p.remedy) (k : ℕ) : verifyTree (lowNode ext) k (lowRoot ext) = false :=
  Boxes.rejected _ _ (lowNode ext) (lowLeaf ext) ![4,4,3,4,25] (fun _ => rfl)
    (lowEntry ext p h he)
    (fun c hu hx a ha => hr (Low.lowLocal ext c a hu ha p h hx he).2.2) k

/-- Failure of the correction lemma would refute all depths of one fixed subdivision. -/
theorem failure_of_counterexample (h : ¬Claim.interval) :
    (∀ k, verifyTree highNode k highRoot = false) ∨
    ∃ ext, ∀ k, verifyTree (lowNode ext) k (lowRoot ext) = false := by
  unfold Claim.interval at h
  push Not at h
  obtain ⟨p,hp,he,hr⟩ := h
  by_cases hh : p.high
  · exact .inl (high_rejected hp hh he)
  exact .inr ⟨decide (threshold < p.D),low_rejected ⟨hp,hh,decide_eq_true_iff⟩ he hr⟩

theorem interval_of_coverage
    (hh : ∃ k, verifyTree highNode k highRoot = true)
    (hl : ∀ ext, ∃ k, verifyTree (lowNode ext) k (lowRoot ext) = true) :
    Claim.interval := by
  by_contra h
  rcases failure_of_counterexample h with he|⟨e,he⟩
  · obtain ⟨k,hk⟩ := hh
    exact Bool.false_ne_true ((he k).symm.trans hk)
  obtain ⟨k,hk⟩ := hl e
  exact Bool.false_ne_true ((he k).symm.trans hk)

