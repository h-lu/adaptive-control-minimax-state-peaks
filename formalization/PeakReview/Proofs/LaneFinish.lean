module

public import PeakReview.Proofs.LaneReverse
public import PeakReview.Proofs.OpenCell

/-! The strict guard and reverse update of the terminal stage. The two input maxima keep arithmetic bounded on lanes which have already closed. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp BatchOp

variable {i : Fin 32} {c t : Cell 9} {j : ℕ}


theorem proj_nonneg (p : Pair n) (a b : Band n) : 0 ≤ (proj p a b).val j := by
  rw [proj_val _ _ _ 0]
  exact Int.ediv_nonneg (le_max_left _ _) (by decide)

def Last.finish (u : Last n) : Output n :=
  let F := max 0 u.F₃
  let G := max 0 u.G₃
  let e := reverse u.s.w.z u.s.w.v u.x u.s.w.a u.s.w.b u.s.q
    u.z F G u.s.q2 u.h u.s.w.m
  e.require ((u.s.r ≤ᵥ u.h) ∧ᵥ (0 ≤ᵥ u.w) ∧ᵥ (u.z ≤ᵥ u.s.q2) ∧ᵥ u.xz.order ∧ᵥ u.xv.order
    ∧ᵥ (0 ≤ᵥ u.F₃) ∧ᵥ (0 ≤ᵥ u.G₃) ∧ᵥ survives u.s.w.a u.s.w.b u.s.q.lo u.z F G)

theorem final_pos {a b : ZI} {q s F G : ℤ} (hz : 0 ≤ s)
    (he : !termPass a b q s F G) : 0 ≤ F ∧ 0 ≤ G := by
  simp only [termPass,Bool.not_eq_true',decide_eq_false_iff_not,not_or] at he
  omega

theorem Last.finish_open (u : Last n) (hz : 0 ≤ u.z.val j)
    (he : (u.get j).finish = some t) : u.finish.Read j t := by
  have e := Depth.extractPass he
  obtain ⟨ef,eg⟩ := final_pos hz e.last
  have hf : (max 0 u.F₃).val j = (u.get j).F₃ := by
    rw [Number.val_max,val_0,f_val,max_eq_right ef]
  have hg : (max 0 u.G₃).val j = (u.get j).G₃ := by
    rw [Number.val_max,val_0,g_val,max_eq_right eg]
  apply Output.Read.guard
  · apply reverse_open
    rw [hf,hg,Base.val_m]
    exact e.reverse
  simp only [Test.val_both,Bool.and_eq_true,order_val,Number.val_le,val_0,
    survives_val,hf,hg,xz_val,xv_val,f_val,g_val]
  exact ⟨⟨⟨⟨⟨⟨⟨decide_eq_true e.hr,decide_eq_true e.j0⟩,decide_eq_true e.hs⟩,e.xz⟩,e.xv⟩,
    decide_eq_true ef⟩,decide_eq_true eg⟩,e.last⟩

def Pair.clean (p : Pair n) : Pair n := ⟨p.x.clean,p.y.clean,p.pos⟩

theorem Pair.keep {p : Pair n} (h : rayOK (p.get j)) : p.clean.get j = p.get j := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  rw [clean,Pair.get,p.x.keep ha,p.y.keep hb];rfl

def Stage.pass (u : Stage n) :=
  if u.w.d=2 then Test.fixed n true else 0 ≤ᵥ u.one.vals.both

theorem Stage.pass_val (u : Stage n)
    (h : (u.get j).w.d=2 ∨ 0 ≤ (u.get j).one.vals.pairSum) : u.pass.val j := by
  unfold pass
  split
  · rfl
  next he =>
    rw [Number.val_le,val_0,Panel.val_both,one_val]
    exact decide_eq_true (h.resolve_left he)

def Stage.next (u : Stage n) (x : Pair n) : Output n :=
  let p := u.capX x
  (u.final p.clean).finish.require ((u.w.g ≤ᵥ u.w.m) ∧ᵥ (0 ≤ᵥ u.w.n₂) ∧ᵥ
    (u.r ≤ᵥ u.q.hi) ∧ᵥ u.vz.order ∧ᵥ u.pass ∧ᵥ p.order)

theorem Stage.next_open (u : Stage n) (x : Pair n)
    (he : (u.get j).next (x.get j) = some t) : (u.next x).Read j t := by
  dsimp only [E7.Stage.next] at he
  obtain ⟨⟨hg,hn,hr⟩,he⟩ := Depth.keepGuard.mp he
  obtain ⟨hd,he⟩ := Depth.keepGuard.mp he
  obtain ⟨hp,he⟩ := Depth.keepGuard.mp he
  obtain ⟨hx,he⟩ := Depth.keepGuard.mp he
  rw [←cap_val'] at hx he
  apply Output.Read.guard
  · apply Last.finish_open _ (proj_nonneg ..)
    rw [final_val,Pair.keep hx]
    exact he
  simp only [Test.val_both,Bool.and_eq_true,Number.val_le,val_0,order_val,pair_val,Base.val_m,
    Base.val_n,vz_val]
  exact ⟨⟨⟨⟨⟨decide_eq_true hg,decide_eq_true hn⟩,decide_eq_true hr⟩,hd⟩,u.pass_val hp⟩,hx⟩

