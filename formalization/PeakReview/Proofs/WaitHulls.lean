module

public import PeakReview.Proofs.WaitingSwitch

/-! Untranslated short hulls lie in the physical prior and obey the first selection rule. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s a b c R q : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Rebase

open Blocks Store

variable {ε v f g : Point} {F H : Rows 2} {S T : Set Point} {r : Run} {k l t m : ℕ}

theorem region_switch (hr : r.valid) (hs : r.switch t)
    (hw : (r.atTime (t-1)).phase = .waiting) (i) : region r t i ⊆ box 2 r.D := by
  cases t with
  | zero => exact (Nat.lt_irrefl _ hs.1).elim
  | succ t =>
    have hg := (wait_eq (t := t) hw).2
    obtain ⟨force,h⟩ := switch_pick hs
    unfold region
    split
    next hb =>
      rw [mem_move hb,h]
      have he : (mem r t).G = 0 := by rw [of_stored hb] at hg;exact hg
      change rectangle (selectFiles _ _ _ _ _) ⊆ _
      unfold selectFiles
      split
      · intro p hp j
        have hh := (file_box r.D ((mem r t).G i) p).mp fun j => ⟨hp.1 j,hp.2 j⟩
        rw [he,Pi.zero_apply,smul_zero,sub_zero] at hh
        exact hh j
      exact fun _ hp j => abs_le.mpr ⟨hp.1 j,hp.2 j⟩
    rw [advance,h]
    intro p hp
    have hn := pick_prior h
    have hh := ((slice_iff hr hn).mp ((Blocks.within hr hn force i).2 hp)).1
    rwa [hg,Pi.zero_apply,smul_zero,sub_zero] at hh

theorem normal_hull (hr : r.valid) (hu : r.untilState t m)
    (hw : (r.atTime (t-1)).phase = .waiting) (ht : t ≤ k) (hk : k ≤ l) (hl : l < m)
    (h3 : l ≤ k+3) : good r.D (r.hull k l) := by
  have hc : ∀ j ∈ Set.Icc t l, (r.atTime j).phase = .centering :=
    fun j hj => hu.2 j hj.1 (hj.2.trans_lt hl)
  have hc' : ∀ j ∈ Set.Icc k l, (r.atTime j).phase = .centering :=
    fun j hj => hc j ⟨ht.trans hj.1,hj.2⟩
  have hh := archived hr h3 hc'
  have ha : k ∈ Set.Icc k l := ⟨le_rfl,hk⟩
  intro i
  refine ⟨⟨_,hh.true_row ha i⟩,(hh.shapes ha i).1,(hh.shapes ha i).2,?_⟩
  refine Set.Subset.trans (hull_sub (F := row r) (k := k) (l := l) (i := i)
    (region_convex hr t i) ?_) (region_switch hr hu.1 hw i)
  exact fun j hj => Set.Subset.trans (region_sub r j i) (region_later hc ⟨ht.trans hj.1,hj.2⟩ i)

theorem hull_run_cut (hr : r.valid) (hu : r.untilState t m) (ht : t ≤ k)
    (hk : k < l) (hl : l < m) (h3 : l ≤ k+3) :
    subsetRows (r.hull (k+1) l) (update (r.hull k l) (r.x k) (r.x (k+1)-predict (r.hull k l) (r.x k))) := by
  have hc : ∀ j ∈ Set.Icc k l, (r.atTime j).phase = .centering :=
    fun j hj => hu.2 j (ht.trans hj.1) (hj.2.trans_lt hl)
  obtain ⟨ha,_,hb⟩ := hulls r hr k l hk.le h3 hc
  rw [←(ha k ⟨le_rfl,hk.le⟩).2.1]
  exact hb k ⟨le_rfl,hk⟩

theorem wait_in (hr : r.valid) (hs : r.switch t) (hw : (r.atTime (t-1)).phase = .waiting)
    (h : rad (evals (single (r.Z t) (r.x t) i) (r.x t)) ≤ 2+2*r.D)
    (hp : p ∈ single (r.Z t) (r.x t) i) : r.D • p ∈ (r.atTime t).F i := by
  cases t with
  | zero => exact (Nat.lt_irrefl _ hs.1).elim
  | succ t =>
    obtain ⟨force,he⟩ := switch_pick hs
    rw [advance,he]
    change _ ∈ Blocks.selected r t force i
    rw [selected_choice hr (pick_prior he),ite_eq_left (show useSlice r t force i from .inr h)]
    exact ⟨p,hp,by rw [(wait_eq (t := t) hw).2];simp⟩

