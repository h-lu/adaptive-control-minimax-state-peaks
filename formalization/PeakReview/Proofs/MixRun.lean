module

public import PeakReview.Proofs.WaitHulls

/-! The first two centering actions at a medium switch give the mixed real data. -/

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

theorem first_selection (hr : r.valid) (hu : r.untilState t m)
    (hw : (r.atTime (t-1)).phase = .waiting) (ht : t ≤ l) (hl : l < m)
    (h2 : l ≤ t+2) : StatePeaks.selected r.D (r.Z t) (r.x t) (reduce r.D (r.hull t l)) := by
  have hf := normal_hull hr hu hw le_rfl ht hl (by omega)
  have hc : ∀ j ∈ Set.Icc t l, (r.atTime j).phase = .centering :=
    fun j hj => hu.2 _ hj.1 (hj.2.trans_lt hl)
  have hu' : ∀ i, ∀ p ∈ r.hull t l i, |p ⬝ᵥ r.x (t-1)-r.x t i| ≤ 1 := by
    intro i
    change r.hull t l i ⊆ {p | |p ⬝ᵥ r.x (t-1)-r.x t i| ≤ 1}
    refine hull_sub (F := row r) (strip_convex _ _ _) ?_
    intro j hj p hp
    have hh := last_two h2 hc hj (i := i) (p := p) hp
    have he := Nat.sub_add_cancel hu.1.1
    have hc' := hu.1.2.2
    rw [←he] at hc' hh
    have hs := newest_strip hr hc' hh
    rw [strip,(wait_eq hw).1,sub_zero,he] at hs
    exact hs
  have hs : subsetRows (reduce r.D (r.hull t l)) (single (r.Z t) (r.x t)) := by
    rintro i _ ⟨p,hp,rfl⟩
    refine ⟨normalize (pos hr) ((hf i).2.2.2 hp),?_⟩
    rw [Run.Z,eval_norm (pos hr)];exact hu' i p hp
  refine ⟨reduce_good (pos hr) hf,hs,?_⟩
  intro i h
  exact Set.Subset.antisymm (hs i) (fun p hp => ⟨_,in_hull ⟨le_rfl,ht⟩ (wait_in hr hu.1 hw h hp),
    inv_smul_smul₀ (pos hr).ne' _⟩)

theorem mix_run (hr : r.valid) (hm : r.large = false) (hu : r.untilState t (t+2))
    (h : signs ε) (i : Fin 2) :
    let R := frame i ε
    let F := axes i ε r.D (r.hull t (t+1))
    StatePeaks.selected r.D (R (r.Z t)) (R (r.x t)) F ∧
    subsetRows (axes i ε r.D (r.atTime (t+1)).F)
      (centeredCut F (R (r.x t)) (r.D⁻¹ • R (r.x (t+1))) (1/r.D)) := by
  have hw := (wait_switch hm hu.1).1
  have hf := normal_hull hr hu hw le_rfl (Nat.le_succ _) (Nat.lt_succ_self _) (by omega)
  refine ⟨push_selection h i (first_selection hr hu hw (Nat.le_succ _) (Nat.lt_succ_self _) (by omega)),?_⟩
  have hs := hull_run_cut hr hu le_rfl (Nat.lt_succ_self t) (Nat.lt_succ_self _) (by omega)
  have hs' : subsetRows (r.atTime (t+1)).F (update (r.hull t (t+1)) (r.x t)
      (r.x (t+1)-predict (r.hull t (t+1)) (r.x t))) :=
    fun _ _ hp => hs _ (in_hull ⟨le_rfl,le_rfl⟩ hp)
  simpa only [one_smul,one_div] using axes_update i h hf (pos hr) zero_le_one hs'

theorem toMixed : Claim.toMixed := by
  intro r hr hm t hu i f hf g hg
  obtain ⟨ε,a,b,h,ha,hb,hd⟩ := orient i (gap (normRow r.D f) (normRow r.D g))
  obtain ⟨hs,hc⟩ := mix_run hr hm hu h i
  have hp := axes_pair h hd hf hg
  have hl := axes_other i ε r.D (Blocks.retained hr (t+1) (other i))
  obtain ⟨hD,hD'⟩ := medium hr hm
  refine ⟨ε,_,_,a,b,_,h,⟨hD,hD',?_,?_,hs,ha,hb,⟨hc 0 hp.1,hc 0 hp.2⟩,hc 1 hl⟩,
    axes_gap h (pos hr) hd _⟩
  · rw [sup h];exact medium_size hr hm hu.1
  rw [wait h];exact (wait_switch hm hu.1).2

