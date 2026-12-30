module

public import PeakReview.Proofs.PointGrid

/-! A bound for endpoint failures along reachable paths. If a surviving pivot has no valid cut, every coordinate has previously crossed the small-width threshold during a contraction. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Depth

open Check


variable {i : Fin 32} {c t y : Cell 9} {k : ℕ}

/-- A coordinate may first become tiny when a guard or a reverse update moves one
of its endpoints. The interval where this happened contains the whole later cell. -/
def clamped (i : Fin 32) (c : Cell 9) (j : Fin 9) : Prop :=
  ∃ x y, subcell (termRoot i) x ∧ termContract i x = some y ∧ subcell y c ∧
    12 < cost W x j ∧ cost W y j ≤ 12

def recorded (i : Fin 32) (c : Cell 9) : Prop :=
  ∀ j, cost W c j ≤ 12 → clamped i c j

theorem clamped.smaller {j : Fin 9} (h : clamped i t j) (hs : subcell t c) :
    clamped i c j := by
  obtain ⟨x,y,hx,he,hy,h₁,h₂⟩ := h
  exact ⟨x,y,hx,he,sub_trans hy hs,h₁,h₂⟩

theorem recordStep (hr : recorded i c) (hc : subcell (termRoot i) c)
    (he : termContract i c = some t) : recorded i t := by
  intro j hj
  have hs := subTerm he
  by_cases h : cost W c j ≤ 12
  · exact (hr j h).smaller hs
  exact ⟨c,t,hc,he,fun k => ⟨le_rfl,(hs k).2.1,le_rfl⟩,lt_of_not_ge h,hj⟩

theorem largestNarrow (t : Cell 9) (h : length (t (pivotI W t)) ≤ 1) :
    narrow W 12 t :=
  fun j => (best W t j).trans ((mul_le_of_le_one_right (w_pos _).le h).trans (w_cap _))

theorem recordCut (hr : recorded i t) (j : Fin 9) (h : ¬ narrow W 250 y)
    (hw : ∀ k, cost W t k ≤ cost W t j) (hs : subcell t y)
    (ho : ∀ k, k ≠ j → y k = t k) (hl : length (t j) ≤ 2*length (y j)+1) :
    recorded i y := by
  intro k hk
  by_cases hkj : k = j
  · subst k
    exfalso
    apply h
    have hle : cost W t j ≤ 250 := calc
      _ ≤ W j * (2*length (y j)+1) := mul_le_mul_of_nonneg_left hl (w_pos _).le
      _ = 2*cost W y j + W j := by unfold cost;ring
      _ ≤ _ := by have := w_cap j;omega
    intro k
    by_cases hkj : k = j
    · subst k; exact hk.trans (by decide)
    unfold cost; rw [ho _ hkj]; exact (hw k).trans hle
  apply clamped.smaller _ hs
  apply hr
  unfold cost at hk; rw [ho _ hkj] at hk; exact hk

set_option maxHeartbeats 2000000 in
theorem rootWide : ∀ i : Fin 32, ∀ j, 12 < cost W (termRoot i) j := by
  decide +kernel

theorem initialRecord (i : Fin 32) : recorded i (termRoot i) :=
  fun j hj => ((rootWide i j).not_ge hj).elim

def noCollapse (i : Fin 32) : Prop :=
  ∀ c t, subcell (termRoot i) c → ¬ narrow W 250 c →
    termContract i c = some t → recorded i c → narrow W 12 t →
    (∀ j, clamped i t j) → False


theorem historyBound (ha : clear i 250) (hb : noCollapse i)
    (hc : subcell (termRoot i) c) (hl : budget W 250 k c)
    (hr : ¬ narrow W 250 c → recorded i c) :
    verifyTree (termNode i) k c = true := by
  induction k generalizing c with
  | zero =>
    rw [verifyTree,termNode,ha c hc (hl.zero w_pos)]
  | succ k ih =>
    rw [verifyTree,termNode]
    cases he : termContract i c with
    | none => rfl
    | some y =>
      have hw : ¬ narrow W 250 c := by
        intro hh
        rw [ha c hc hh] at he
        contradiction
      have hy := subTerm he
      have hr' := recordStep (hr hw) hc he
      have hg : 1 < length (y (pivotI W y)) := by
        by_contra! h
        have hm := largestNarrow y h
        exact hb c y hc hw he (hr hw) hm fun j => hr' j (hm j)
      let j := pivotI W y
      let a := ((y j).lo+(y j).hi)/2
      have hm : (y j).lo < a ∧ a < (y j).hi := by
        change 1 < (y j).hi-(y j).lo at hg
        unfold a;omega
      have hs : subcell y y := fun j => ⟨le_rfl,(hy j).2.1,le_rfl⟩
      obtain ⟨h₁,h₂,_⟩ := cut hs 1 j a hm
      let l := Function.update y j ⟨(y j).lo,a⟩
      let r := Function.update y j ⟨a,(y j).hi⟩
      have bl : 2*length (l j) ≤ length (y j)+1 ∧ length (y j) ≤ 2*length (l j)+1 := by
        dsimp only [length,l,a]; rw [Function.update_self]; dsimp only;omega
      have br : 2*length (r j) ≤ length (y j)+1 ∧ length (y j) ≤ 2*length (r j)+1 := by
        dsimp only [length,r,a]; rw [Function.update_self]; dsimp only;omega
      have hj := fun a => best W y a
      have hleft := ih (sub_trans (sub_trans hc hy) h₁) ((hl.reduce hy).drop w_pos h₁ j hj bl.1)
        fun hw' => recordCut hr' j hw' hj h₁ (fun _ h => Function.update_of_ne h _ _) bl.2
      have hright := ih (sub_trans (sub_trans hc hy) h₂) ((hl.reduce hy).drop w_pos h₂ j hj br.1)
        fun hw' => recordCut hr' j hw' hj h₂ (fun _ h => Function.update_of_ne h _ _) br.2
      have hcut : bisectI W y = .branch l r := ite_eq_left hm
      unfold W at hcut
      dsimp only
      rw [hcut]
      exact Bool.and_eq_true_iff.mpr ⟨hleft,hright⟩

theorem historyRoot (ha : clear i 250) (hb : noCollapse i) :
    verifyTree (termNode i) 144 (termRoot i) = true :=
  historyBound ha hb (input_root i) (input_budget i) fun _ => initialRecord i

