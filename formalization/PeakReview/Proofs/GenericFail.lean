module

public import PeakReview.Proofs.GenericPair

/-! Reduce a violation at the dominant ratio to a generic ordered pair with positive trace defect. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

namespace Pair

variable {d : Pair} {first : Bool}

theorem Legal.widths (H : d.Legal first) :
    0 ≤ d.a ∧ d.a ≤ 1 ∧ 0 ≤ d.b ∧ d.b ≤ 1 ∧ |d.r| ≤ 1 := by
  cases first
  · have h : d.swap.Good := H
    exact ⟨h.b,h.b₁,h.a,h.a₁,by rw [←swap_r];exact h.r₁⟩
  have h : d.Good := H
  exact ⟨h.a,h.a₁,h.b,h.b₁,h.r₁⟩

theorem generic (H : d.Legal first) (hz : 1 ≤ d.Z) (ht : |d.t| ≤ d.Z) (hs : |d.s| ≤ 1/2)
    (hf : ¬d.goal first (clip (d.X/d.Z))) : ∃ d : Pair, d.Generic first := by
  obtain ⟨a,b,ha,hb,hab,hr,hr',hs'⟩ := exists_tilt d hz ht
  obtain ⟨ha₀,ha₁,hb₀,hb₁,hu⟩ := H.widths
  have hu' : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := (gt_mem_nhds (by norm_num : (0:ℝ) < 1) :
    ∀ᶠ ε : ℝ in 𝓝 0, ε < 1).filter_mono nhdsWithin_le_nhds
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, (d.perturb a b ε).Generic first := by
    filter_upwards [hu',avoid_zero d.r hr,avoid_zero (d.a-d.b) (sub_ne_zero.mpr hab),
      bad_open d first a b hf,self_mem_nhdsWithin] with ε he' hr₀ hne hfail he
    have he₀ : 0 < ε := he
    refine ⟨H.perturb ha hb hr' he₀ he',hz,ht,
      ⟨mix_pos ha₀ ha.1 he₀ he',mix_lt ha₁ ha.2 he₀ he'⟩,
      ⟨mix_pos hb₀ hb.1 he₀ he',mix_lt hb₁ hb.2 he₀ he'⟩,?_,?_,?_,hfail⟩
    · rw [pert_r]
      exact ⟨abs_pos.mpr hr₀,mix_abs hu hr' he₀ he'⟩
    · intro hh
      apply hne
      change mix d.a a ε = mix d.b b ε at hh
      unfold mix at hh ⊢;linarith
    rw [pert_s]
    exact shrink (mix_abs hs hs' he₀ he').le he₀ he'
  obtain ⟨ε,he⟩ := h.exists
  exact ⟨_,he⟩

theorem from_closed (H : d.Legal first) (hz : 1 ≤ |d.Z|) (ht : |d.t| ≤ |d.Z|)
    (hs : |d.s| ≤ 1/2) (hf : ¬d.goal first (clip (d.X/d.Z))) :
    ∃ d : Pair, d.Generic first := by
  rcases le_total 0 d.Z with h|h
  · rw [abs_of_nonneg h] at hz ht
    exact generic H hz ht hs hf
  rw [abs_of_nonpos h] at hz ht
  apply generic H.rev hz (by change |-d.t| ≤ -d.Z;rwa [abs_neg]) (by simpa using hs)
  rw [rev_X,show d.rev.Z = -d.Z from rfl,neg_div_neg_eq,rev_goal]
  exact hf

theorem Generic.flip (H : d.Generic first) : d.flip.Generic first := by
  refine ⟨H.legal.flip,H.Z,H.t,H.a,H.b,H.u,H.distinct,by simpa using H.s,?_⟩
  rw [flip_X,neg_div,clip_neg,flip_goal]
  exact H.fail

def excessAt (d : Pair) (first : Bool) := d.h+d.f-clip (d.X/d.Z)-d.cost first

theorem Generic.orient (H : d.Generic first) :
    ∃ t : Pair, t.Generic first ∧ 0 < t.excessAt first := by
  have ht : d.cost first < |d.h+d.f-clip (d.X/d.Z)| := by
    by_contra! hh
    apply H.fail
    rw [goal,d.identity]
    apply (abs_sub _ _).trans
    rw [abs_mul,add_comm]
    exact add_le_add H.legal.det₂ (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
  rcases lt_abs.mp ht with h|h
  · exact ⟨d,H,sub_pos.mpr h⟩
  refine ⟨d.flip,H.flip,?_⟩
  rw [excessAt,flip_X,neg_div,clip_neg]
  change 0 < -d.h+-d.f- -clip (d.X/d.Z)-d.cost first
  linarith

