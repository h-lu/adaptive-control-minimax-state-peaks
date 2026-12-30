module

public import PeakReview.Proofs.Signing

/-! When the first crossing and the permanent switch can occur in a retained segment. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Replay

variable {D : ℝ} {K : Policy n} {l : List (Vec n)} {z : Vec n} {flag : Bool} {stop : Option ℕ}

def read (l : List (Vec n)) (j : ℕ) := l[j]?.getD 0

def phase (D : ℝ) (K : Policy n) (l : List (Vec n)) (flag : Bool) (stop : Option ℕ) : Prop :=
  match stop with
  | some s => s < l.length ∧ ready D (read l) s ∧
      ∃ t : ℕ, (t = 1 ∨ t = 2) ∧ t < s ∧ factor n / D ≤ ‖read l t‖ ∧
        ∀ i, t < i → i < s → ¬ ready D (read l) i
  | none =>
    if flag then
      ∃ t : ℕ, (t = 1 ∨ t = 2) ∧ t < l.length ∧ factor n / D ≤ ‖read l t‖ ∧
        ∀ i, t < i → i < l.length → ¬ ready D (read l) i
    else l.length ≤ 2 ∧ (1 < ‖K [0]‖ → l = [0])

def nextStop (D : ℝ) (l : List (Vec n)) (z : Vec n) (flag : Bool) (stop : Option ℕ) :=
  match stop with
  | some s => some s
  | none =>
    if flag = true ∧ ready D (read (l ++ [z])) l.length then some l.length else none

theorem read_old (l : List (Vec n)) (z : Vec n) {j : ℕ} (hj : j < l.length) :
    read (l ++ [z]) j = read l j := by
  rw [read,List.getElem?_append_left hj]; rfl

theorem read_new (l : List (Vec n)) (z : Vec n) :
    read (l ++ [z]) l.length = z := by
  rw [read,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl

theorem ready_old (D : ℝ) (l : List (Vec n)) (z : Vec n) {j : ℕ} (hj : j < l.length) :
    ready D (read (l ++ [z])) j ↔ ready D (read l) j :=
  ready_congr fun _ h => read_old l z (h.trans_lt hj)

theorem phase_step (h : phase D K l flag stop) (hn : l ≠ [])
    (henter : flag = false → stop = none → factor n / D ≤ ‖z‖) :
    phase D K (l ++ [z]) (flag || decide (factor n / D ≤ ‖z‖)) (nextStop D l z flag stop) := by
  cases stop with
  | some s =>
    obtain ⟨hs,hr,j,ht,hj,he,hw⟩ := h
    refine ⟨by simp;omega,(ready_old _ _ _ hs).mpr hr,j,ht,hj,
      by rwa [read_old _ _ (hj.trans hs)],?_⟩
    exact fun i hi hi' h => hw i hi hi' ((ready_old _ _ _ (hi'.trans hs)).mp h)
  | none =>
    cases flag with
    | false =>
      have hz := henter rfl rfl
      have hl := (show l.length ≤ 2 ∧ _ from h).1
      simp only [phase,nextStop,Bool.false_eq_true,false_and,↓reduceIte,
        decide_eq_true hz,Bool.or_true,List.length_append,List.length_singleton]
      have hp := List.length_pos_iff.mpr hn
      exact ⟨l.length,by omega,by omega,by rwa [read_new],by intro;omega⟩
    | true =>
      simp only [phase,↓reduceIte] at h
      obtain ⟨t,ht,hl,he,hw⟩ := h
      simp only [nextStop,true_and]
      by_cases hr : ready D (read (l ++ [z])) l.length
      · rw [ite_eq_left hr]
        refine ⟨by simp,hr,t,ht,hl,by rwa [read_old _ _ hl],?_⟩
        exact fun i hi hi' h => hw i hi hi' ((ready_old _ _ _ hi').mp h)
      rw [ite_eq_right hr]
      simp only [phase,Bool.true_or,↓reduceIte,List.length_append,List.length_singleton]
      refine ⟨t,ht,by omega,by rwa [read_old _ _ hl],?_⟩
      intro i hi hi'
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi') with e|e
      · rwa [e]
      exact fun hr' => hw i hi e ((ready_old _ _ _ e).mp hr')

theorem law_keeps (D : ℝ) (K : Policy n) (l : List (Vec n)) (z : Vec n)
    (flag : Bool) (stop : Option ℕ) :
    ∀ h : List (Vec n), h ≠ [] → h.length ≤ l.length →
      localLaw D K (nextStop D l z flag stop) h = localLaw D K stop h := by
  intro h hn hl
  cases stop with
  | some => rfl
  | none =>
    simp only [nextStop]
    split
    · exact switch_before hn hl
    · rfl

theorem law_after (D : ℝ) (K : Policy n) (l : List (Vec n)) (z : Vec n)
    (flag : Bool) (stop : Option ℕ) (hp : phase D K l flag stop) :
    let stop' := nextStop D l z flag stop
    let h := l ++ [z]
    let F := rowsAt (prior n D) (localLaw D K stop') h
    localLaw D K stop' h = if stop'.isSome then onRows F predict z else scaled D K h := by
  have hbound : ∀ j, nextStop D l z flag stop = some j → j ≤ l.length := by
    cases stop with
    | some s =>
      intro j hj
      have he : s = j := Option.some.inj hj
      exact he ▸ (show s < l.length ∧ _ from hp).1.le
    | none =>
      simp only [nextStop]
      split <;> simp
  dsimp only
  cases h : nextStop D l z flag stop with
  | none => rfl
  | some j =>
    have he := hbound j h
    simp only [localLaw, Option.isSome_some, ↓reduceIte]
    rw [switch_after (by simpa using he),last_snoc]

