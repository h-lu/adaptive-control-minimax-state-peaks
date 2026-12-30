module

public import PeakReview.Proofs.PathBudget

/-! Every unsuccessful integer tree would reach a failed split on a contracted cell by the same budget. No reachability assumption is imposed on the root. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Depth

open Check


variable {i : Fin 32} {c t y l r z : Cell 9} {k : ℕ}

theorem notClosed (ha : clear i 250) (hc : subcell (termRoot i) c)
    (he : verifyTree (termNode i) k c ≠ true) :
    ¬narrow W 250 c ∧ ∃ t, termContract i c = some t := by
  cases h : termContract i c with
  | none =>
    apply False.elim
    apply he
    cases k <;> rw [verifyTree,termNode,h]
  | some t =>
    refine ⟨fun hh => ?_,t,rfl⟩
    rw [ha c hc hh] at h
    contradiction

theorem Risk.prepend {j : Fin 9} (hs : bisectI W t = .branch l r)
    (hc : CutTo t c j) (hw : c = l ∨ c = r)
    (he : termContract i c = some y) (hh : Risk i y) : Risk i t := by
  obtain ⟨z,hz,hy,hp⟩ := hh
  refine ⟨z,hz,sub_trans (sub_trans hc.contained (subTerm he)) hy,.fork hs ?_ hy hp⟩
  rcases hw with rfl|rfl
  · exact .inl he
  exact .inr he

theorem failure (ha : clear i 250) (hc : Reached i c) (hb : budget W 250 k c)
    (hn : verifyTree (termNode i) k c ≠ true) :
    ∃ t, termContract i c = some t ∧ Risk i t := by
  induction k generalizing c with
  | zero => exact ((notClosed ha (reached hc).1 hn).1 (hb.zero w_pos)).elim
  | succ k ih =>
    have hv := (reached hc).1
    obtain ⟨_,t,he⟩ := notClosed ha hv hn
    have ht := subTerm he
    have hroot := sub_trans hv ht
    refine ⟨t,he,?_⟩
    by_cases hg : 1 < length (t (pivotI W t))
    · obtain ⟨l,r,hs,hl,hr⟩ := forked hroot hg
      have advance (y : Cell 9) (hy : CutTo t y (pivotI W t)) (hw : y=l ∨ y=r)
          (hh : verifyTree (termNode i) k y ≠ true) : Risk i t := by
        have hf := (notClosed ha (sub_trans hroot hy.contained) hh).1
        obtain ⟨v,hyv,hv⟩ := ih (.cut hc he hy hf)
          ((hb.reduce ht).drop w_pos hy.contained _ hy.best hy.upper) hh
        exact hv.prepend hs hy hw hyv
      unfold W at hs
      rw [verifyTree,termNode,he] at hn
      dsimp only at hn
      rw [hs] at hn
      by_cases hh : verifyTree (termNode i) k l = true
      · exact advance r hr (.inr rfl) fun h => hn (Bool.and_eq_true_iff.mpr ⟨hh,h⟩)
      exact advance l hl (.inl rfl) hh
    have hl := le_of_not_gt hg
    exact ⟨t,⟨c,hc,he,largestNarrow t hl⟩,fun j => ⟨le_rfl,(ht j).2.1,le_rfl⟩,.last hl⟩

theorem safe_root (ha : clear i 250)
    (hs : ∀ t, termContract i (termRoot i) = some t → ¬Risk i t) :
    verifyTree (termNode i) 144 (termRoot i) = true := by
  by_contra hh
  obtain ⟨t,he,hp⟩ := failure ha .root (input_budget i) hh
  exact hs t he hp

