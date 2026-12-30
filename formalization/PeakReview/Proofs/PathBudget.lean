module

public import PeakReview.Proofs.ParameterFace

/-! Exact descent on the subset of contractions that could witness an endpoint failure. Every such descent spends a unit of the original budget. -/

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

structure CutTo (t c : Cell 9) (j : Fin 9) : Prop where
  contained : subcell t c
  best : ∀ k, cost W t k ≤ cost W t j
  other : ∀ k, k ≠ j → c k = t k
  left : (c j).lo = (t j).lo ∨ (c j).hi = (t j).hi
  lower : length (t j) ≤ 2*length (c j)+1
  upper : 2*length (c j) ≤ length (t j)+1

theorem forked (ht : subcell (termRoot i) t) (hg : 1 < length (t (pivotI W t))) :
    ∃ l r, bisectI W t = .branch l r ∧
      CutTo t l (pivotI W t) ∧ CutTo t r (pivotI W t) := by
  let j := pivotI W t
  let a := ((t j).lo+(t j).hi)/2
  have hm : (t j).lo < a ∧ a < (t j).hi := by
    change 1 < (t j).hi-(t j).lo at hg
    unfold a; omega
  have hs : subcell t t := fun j => ⟨le_rfl,(ht j).2.1,le_rfl⟩
  obtain ⟨h₁,h₂,_⟩ := cut hs 1 j a hm
  let l := Function.update t j ⟨(t j).lo,a⟩
  let r := Function.update t j ⟨a,(t j).hi⟩
  have hj := fun k => best W t k
  refine ⟨l,r,ite_eq_left hm,⟨h₁,hj,fun _ h => Function.update_of_ne h _ _,?_,?_,?_⟩,
    ⟨h₂,hj,fun _ h => Function.update_of_ne h _ _,?_,?_,?_⟩⟩
  all_goals simp only [l,r,Function.update_self,length,a,j,or_true,true_or]
  all_goals omega

inductive Reached (i : Fin 32) : Cell 9 → Prop
  | root : Reached i (termRoot i)
  | cut {c t y : Cell 9} {j : Fin 9} :
      Reached i c → termContract i c = some t → CutTo t y j →
      (¬ narrow W 250 y) → Reached i y

theorem reached (hc : Reached i c) : subcell (termRoot i) c ∧ recorded i c := by
  induction hc with
  | root => exact ⟨input_root i,initialRecord i⟩
  | @cut c t y j _ he hs hw ih =>
    exact ⟨sub_trans (sub_trans ih.1 (subTerm he)) hs.contained,
      recordCut (recordStep ih.2 ih.1 he) j hw hs.best hs.contained hs.other hs.lower⟩

def Endpoint (i : Fin 32) (t : Cell 9) : Prop :=
  ∃ c, Reached i c ∧ termContract i c = some t ∧ narrow W 12 t

theorem Endpoint.all (h : Endpoint i t) : ∀ j, clamped i t j := by
  obtain ⟨_,hc,he,hw⟩ := h
  obtain ⟨hx,hr⟩ := reached hc
  exact fun j => recordStep hr hx he j (hw j)

/-- The terminal point is fixed throughout one chain of proposed failures. -/
inductive Chain (i : Fin 32) (z : Cell 9) : Cell 9 → Prop
  | last :  length (z (pivotI W z)) ≤ 1 → Chain i z z
  | fork {t l r y : Cell 9} : bisectI W t = .branch l r →
      (termContract i l = some y ∨ termContract i r = some y) → subcell y z → Chain i z y → Chain i z t

def Risk (i : Fin 32) (t : Cell 9) : Prop :=
  ∃ z, Endpoint i z ∧ subcell t z ∧ Chain i z t

theorem Risk.next (hr : Risk i t) (hs : bisectI W t = .branch l r) :
    ∃ y, (termContract i l = some y ∨ termContract i r = some y) ∧ Risk i y := by
  obtain ⟨z,hz,ht,hc⟩ := hr
  cases hc with
  | last hl =>
    unfold bisectI at hs
    dsimp only at hs
    split at hs
    · unfold length at hl;omega
    contradiction
  | @fork _ _ _ y he hy' hy hp =>
    rw [he] at hs
    cases hs
    exact ⟨y,hy',z,hz,hy,hp⟩

