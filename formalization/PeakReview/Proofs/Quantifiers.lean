module

public import PeakReview.Proofs.Bellman

/-! Equation (7.7) with one terminal matrix and the full weak comparison. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D L : ℝ} {F : Rows n}

theorem posterior_snoc (F : Rows n) (o : List (Observation n)) (x y : Vec n) :
    posterior F (o ++ [⟨x,y⟩]) = update (posterior F o) x y := by
  ext i a
  simp only [posterior, update, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
    or_imp, forall_and, forall_eq, and_assoc]

@[simp] theorem posterior_nil (F : Rows n) : posterior F [] = F := by
  ext i a
  simp [posterior]

theorem vacuous_game (T : ℕ) (x : Vec n) (o : List (Observation n)) (xs : List (Vec n))
    (h : ¬ populated (posterior (prior n D) o)) : game D L n T x o xs := by
  induction T generalizing x o xs with
  | zero =>
    rw [game]
    exact fun _ ha => (h (pop_of_fits ha)).elim
  | succ T ih =>
    rw [game]
    refine ⟨0,fun z => ih z _ _ ?_⟩
    rw [posterior_snoc]
    intro hp
    apply h
    intro i
    obtain ⟨a,ha,_⟩ := hp i
    exact ⟨a,ha⟩

theorem game_iff (hn : 1 ≤ n) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (T : ℕ) (x : Vec n) (o : List (Observation n)) (xs : List (Vec n))
    (hf : good D (posterior (prior n D) o))
    (hx : (∀ z ∈ xs, ‖z‖ ≤ L) → ‖x‖ ≤ L) :
    game D L n T x o xs ↔ (∀ z ∈ xs, ‖z‖ ≤ L) ∧
      value (posterior (prior n D) o) x T ≤ ENNReal.ofReal L := by
  induction T generalizing x o xs with
  | zero =>
    rw [game, value_zero (pop_of_good hf), ENNReal.ofReal_le_ofReal_iff hL]
    obtain ⟨A,ha⟩ := exists_fits (pop_of_good hf)
    exact ⟨fun h => ⟨h A ha,hx (h A ha)⟩,fun h _ _ => h.1⟩
  | succ T ih =>
    let F := posterior (prior n D) o
    have hs (u z : Vec n) (hy : z-u ∈ observations F x) :
        game D L n T z (o ++ [⟨x,z-u⟩]) (xs ++ [z]) ↔
        (∀ b ∈ xs ++ [z], ‖b‖ ≤ L) ∧
          value (update F x (z-u)) z T ≤ ENNReal.ofReal L := by
      rw [ih _ _ _ (by rw [posterior_snoc]; exact update_good hf hy)
        (fun h => h _ (by simp)), posterior_snoc]
    rw [game, bellman_eq hn hD hf, max_le_iff, ENNReal.ofReal_le_ofReal_iff hL]
    constructor
    · rintro ⟨u,hu⟩
      have hy (y : Vec n) (h : y ∈ observations F x) :
          (∀ b ∈ xs ++ [u+y], ‖b‖ ≤ L) ∧ value (update F x y) (u+y) T ≤ ENNReal.ofReal L := by
        simpa only [add_sub_cancel_left] using
          (hs u (u+y) (by simpa only [add_sub_cancel_left] using h)).mp (hu (u+y))
      obtain ⟨y,hm⟩ := obs_ne (pop_of_good hf) x
      have hp := fun z hz => (hy y hm).1 z (List.mem_append_left _ hz)
      exact ⟨hp,hx hp,iInf_le_of_le u (iSup_le fun v => (hy v.val v.property).2)⟩
    · rintro ⟨hp,_,hb⟩
      obtain ⟨u,hu⟩ := worst_min hn hD (finite_dp hn hD T).1 hf x
      refine ⟨u,?_⟩
      intro z
      by_cases h : z-u ∈ observations F x
      · apply (hs _ _ h).mpr
        have hval : value (update F x (z-u)) z T ≤ ENNReal.ofReal L := by
          have he := (succ_le_worst (k := T) (u := u) h).trans (hu.le.trans hb)
          rwa [add_sub_cancel] at he
        have hz : ‖z‖ ≤ L := (ENNReal.ofReal_le_ofReal_iff hL).mp
          ((norm_le_value (pop_of_good (update_good hf h))).trans hval)
        exact ⟨by simpa only [List.mem_append, List.mem_singleton, or_imp, forall_and,
          forall_eq] using And.intro hp hz,hval⟩
      · exact vacuous_game _ _ _ _ (by rw [posterior_snoc]; exact h)

theorem quantifiers : Claim.quantifiers := by
  intro n hn T D L hD hL
  rw [game_iff hn hD hL _ _ _ _ (by rw [posterior_nil]; exact prior_good _ hD)
    (by simpa using hL), posterior_nil]
  simp [V]

