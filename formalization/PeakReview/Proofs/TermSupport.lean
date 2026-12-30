module

public import PeakReview.Proofs.Collect

/-! Sorting and collecting sparse polynomials yields distinct powers, without adding new ones. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

abbrev Entry := List ℕ × ℤ

def before (a b : Entry) := !b.1.lex a.1

theorem before_iff (a b : Entry) : before a b = true ↔ a.1 ≤ b.1 := by
  simp [before]

theorem sorted (l : List Entry) :
    (l.mergeSort before).Pairwise (fun a b => a.1 ≤ b.1) := by
  have h := List.pairwise_mergeSort (le := before)
    (by simp only [before_iff];exact fun _ _ _ h k => h.trans k)
    (by simp only [Bool.or_eq_true,before_iff];exact fun _ _ => le_total ..) l
  exact h.imp fun {_ _} => (before_iff ..).mp

theorem source (l r : List Entry) (a : Entry) (ha : a ∈ l.foldl gather r) :
    ∃ b ∈ r ++ l, b.1 = a.1 := by
  induction l generalizing r with
  | nil => exact ⟨a, by simpa using ha,rfl⟩
  | cons b l ih =>
    rw [List.foldl_cons] at ha
    obtain ⟨v,hv,hp⟩ := ih _ ha
    rcases List.mem_append.mp hv with h|h
    · cases r with
      | nil => simp [gather] at h; exact ⟨b,by simp,h ▸ hp⟩
      | cons c r =>
        dsimp only [gather] at h
        split at h
        · rcases List.mem_cons.mp h with rfl|h'
          · exact ⟨b,by simp,hp⟩
          exact ⟨v,by simp [h'],hp⟩
        rcases List.mem_cons.mp h with rfl|h'
        · exact ⟨_,by simp,hp⟩
        exact ⟨_,List.mem_append.mpr (.inl h'),hp⟩
    exact ⟨_,List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h)),hp⟩

theorem distinct (l r : List Entry) (hl : l.Pairwise (fun a b => a.1 ≤ b.1))
    (hr : r.Pairwise (fun a b => b.1 < a.1))
    (hs : ∀ a ∈ r, ∀ b ∈ l, a.1 ≤ b.1) :
    (l.foldl gather r).Pairwise (fun a b => b.1 < a.1) := by
  induction l generalizing r with
  | nil => exact hr
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := List.pairwise_cons.mp hl
    rw [List.foldl_cons]
    apply ih _ hl
    · cases r with
      | nil => simp [gather]
      | cons c r =>
        have ⟨hc,ht⟩ := List.pairwise_cons.mp hr
        have hcb := hs c (by simp) b (by simp)
        dsimp only [gather]
        split
        · next he =>
          have he' := beq_iff_eq.mp he
          exact List.pairwise_cons.mpr ⟨fun a ha => he'.symm ▸ hc a ha,ht⟩
        · next he =>
          have hlt := lt_of_le_of_ne hcb (Ne.symm (by simpa using he))
          refine List.pairwise_cons.mpr ⟨fun a ha => ?_,hr⟩
          rcases List.mem_cons.mp ha with rfl|ha
          · exact hlt
          exact (hc _ ha).trans hlt
    intro v hv w hw
    have hbw := hb w hw
    cases r with
    | nil => simp [gather] at hv; exact hv.symm ▸ hbw
    | cons c r =>
      simp only [gather] at hv
      split at hv
      · rcases List.mem_cons.mp hv with rfl|hv
        · exact hbw
        exact hs _ (List.mem_cons_of_mem _ hv) _ (List.mem_cons_of_mem _ hw)
      rcases List.mem_cons.mp hv with rfl|hv
      · exact hbw
      exact hs _ hv _ (List.mem_cons_of_mem _ hw)


def entries (l : List (TermZ n)) :=
  (l.filter (fun a => a.2 != 0)).map fun a => (List.ofFn a.1,a.2)

def done (l : List (TermZ n)) :=
  (((entries l).mergeSort before).foldl gather []).filter (fun a => a.2 != 0)

theorem origin (l : List (TermZ n)) {v : Entry} (hv : v ∈ done l) :
    ∃ b ∈ l, b.2 ≠ 0 ∧ List.ofFn b.1 = v.1 := by
  obtain ⟨b,hb,he⟩ := source ((entries l).mergeSort before) [] v (List.mem_filter.mp hv).1
  rw [List.nil_append,(List.mergeSort_perm _ _).mem_iff] at hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact ⟨a,(List.mem_filter.mp ha).1,bne_iff_ne.mp (List.mem_filter.mp ha).2,he⟩

theorem decode_of_mem (l : List (TermZ n)) {v : Entry} (hv : v ∈ done l) :
    List.ofFn (decode (n := n) v).1 = v.1 := by
  obtain ⟨a,_,_,he⟩ := origin l hv
  obtain ⟨w,c⟩ := v
  dsimp at he
  subst w
  simp [decode]

theorem power_source (l : List (TermZ n)) {a : TermZ n} (ha : a ∈ (collectTerms l).terms) :
    ∃ b ∈ l, b.2 ≠ 0 ∧ b.1 = a.1 := by
  change a ∈ (done l).map decode at ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hb,hz,he⟩ := origin l hv
  exact ⟨b,hb,hz,List.ofFn_injective (he.trans (decode_of_mem l hv).symm)⟩

def reduced (p : SP n) :=
  (p.terms.map Prod.fst).Nodup ∧ ∀ a ∈ p.terms, a.2 ≠ 0

theorem reduces (l : List (TermZ n)) : reduced (collectTerms l) := by
  change (((done l).map (decode (n := n))).map Prod.fst).Nodup ∧
    ∀ a ∈ (done l).map (decode (n := n)), a.2 ≠ 0
  constructor
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_map]
    have hd : (done l).Pairwise (fun a b => b.1 < a.1) :=
      (distinct _ [] (sorted (entries l)) (by simp) (by simp)).filter _
    apply hd.imp_of_mem
    intro a b ha hb hlt he
    apply hlt.ne'
    exact (decode_of_mem l ha).symm.trans
      ((congrArg List.ofFn he).trans (decode_of_mem l hb))
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  exact bne_iff_ne.mp (List.mem_filter.mp hv).2

