module

public import PeakReview.Proofs.MixedEnd

/-! Read the last frozen guard in the short and long case respectively. Earlier acceptance is compatible with every later comparison. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def remains (mode : ℕ) (z v : Ray) (a b g r : ZI) : Option (Cell 6) := do
  let N := mScale
  let q := N/2
  let raw := tightenI N v z a b r.hi g.hi (crossI 1 v z)
  guard (ordered raw)
  let det := absI raw
  let B := fromSlabI true N v z det v.x v.y a.lo b.lo g.lo
  let G := slabBound N N v z det.hi N N N
  let R := min G B.r
  guard (mode ≠ 1 ∨ 14*N ≤ 3*R)
  let q := max q r.lo
  let q := if mode = 1 then max q (2*N*N/(R-2*N)) else q
  let F := min (R-r.lo) (slabBound N N v z det.hi (N-g.lo/2) (N-a.lo/2) (N-b.lo/2))
  let pass := fun f u => mixPass a b f u r.lo q g
  guard (!pass F G)
  let G := min G B.s
  guard (!pass F G)
  guard (0 ≤ B.pairSum)
  let F := min F B.half
  guard (!pass F G)
  guard (mode ≠ 0 ∨ pass (min F B.bias) G = false)
  return ![z.x,z.y,v.x,v.y,a,b]

structure Six where
  z : Duo
  v : Duo
  a : Band
  b : Band

def Six.val (c : Six) : Cell 6 :=
  ![c.z.x.val,c.z.y.val,c.v.x.val,c.v.y.val,c.a.val,c.b.val]

def Six.sized (c : Six) : Prop := c.a.h ≤ scale ∧ c.b.h ≤ scale

theorem remains_open {d : ℕ} (hd : d < 2) {m : Data} {p t : Duo} {s u : Bool} {y : Cell 6}
    (h : remains d (t.val u) (p.val s) m.a.val m.b.val m.g.val m.r.val = some y) :
    Last m d (p.val s) (t.val u) ∧ y = (Six.mk t p m.a m.b).val := by
  dsimp only [remains] at h
  obtain ⟨hraw,h⟩ := guard_some.mp h
  obtain ⟨hR,h⟩ := guard_some.mp h
  obtain ⟨_,h⟩ := guard_some.mp h
  obtain ⟨_,h⟩ := guard_some.mp h
  obtain ⟨hpair,h⟩ := guard_some.mp h
  obtain ⟨hF,h⟩ := guard_some.mp h
  obtain ⟨hb,hy⟩ := guard_some.mp h
  rw [Option.pure_def,Option.some.injEq] at hy
  refine ⟨⟨hraw,hR,hpair,?_⟩,hy.symm⟩
  have hnot {b : Bool} (h : (!b) = true) : b = false := by cases b <;> simp_all only [Bool.not_true,Bool.false_eq_true]
  by_cases hx : d = 1
  · simp only [hx,ite_true] at hF ⊢
    exact hnot hF
  simp only [hx,ite_false] at hb ⊢
  exact hb.resolve_left (not_not.mpr (by omega))

