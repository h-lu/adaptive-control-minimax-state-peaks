module

public import PeakReview.Proofs.MixedSample

/-! For either large-Z mixed region, an open frozen cell determines its contracted unsigned cell uniquely, regardless of which guard is tested first by the checker. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def Six.startZ (c : Six) := c.z.norm scale
def Six.startV (c : Six) := (c.v.norm 1250000).sum 2000000
def Six.first (c : Six) (u : Bool) :=
  shrink c.startZ c.a c.b u (scale *ₙ scale)
def Six.second (c : Six) (u s : Bool) :=
  shrink c.startV (c.first u).a (c.first u).b s (scale *ₙ rMax)
def Six.reading (c : Six) (u s : Bool) :=
  let next := c.second u s
  view (c.first u).p next.p next.a next.b s u

def Six.keep (c : Six) (d : ℕ) (u s : Bool) :=
  c.startZ.good && c.startV.good && (c.first u).good && (c.second u s).good &&
    (c.reading u s).open d s u

def beginRaw (c : Six) (d : ℕ) (u s : Bool) : Option (Cell 6) := do
  let z := c.startZ.val u
  let v := c.startV.val s
  guard (rayOK z && rayOK v)
  let (z,a,b) ← contractI scale z c.a.val c.b.val scale
  let (v,a,b) ← contractI scale v a b rMax
  sample d z v a b

theorem initial_eq (i : Fin 12) (hd : i.val / 4 < 2) (c : Six) :
    mixContract i c.val = beginRaw c (i.val/4) (posBit i.val 1) (posBit i.val 0) := by
  have h : i.val/4 ≠ 2 := by omega
  dsimp only [mixContract]
  simp only [ite_eq_right h]
  have h₁ : minNormI (c.z.val (posBit i.val 1)) mScale =
      c.startZ.val (posBit i.val 1) := norm_val ..
  have h₂ : minSumI (minNormI (c.v.val (posBit i.val 0)) (5*mScale/4)) (2*mScale) =
      c.startV.val (posBit i.val 0) := by
    rw [show 5*mScale/4 = (↑(1250000:ℕ):ℤ) by decide,
      show 2*mScale = (↑(2000000:ℕ):ℤ) by decide,norm_val,sum_val]
    rfl
  unfold beginRaw
  rw [← h₁,← h₂]
  rfl

theorem keep_open {c : Six} {d : ℕ} {u s : Bool} {y : Cell 6}
    (hd : d < 2) (hc : c.sized) (h : beginRaw c d u s = some y) :
    c.keep d u s ∧ y = (c.reading u s).c.val ∧ (c.reading u s).c.sized := by
  dsimp only [beginRaw] at h
  obtain ⟨ho,h⟩ := guard_some.mp h
  rw [duo_good,duo_good] at ho
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hf,rfl⟩ := shrink_val hr
  obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hs,rfl⟩ := shrink_val hq
  have h₁ := from_shrink hf
  have h₂ := from_shrink hs
  have ha := (h₂.2.2.1.trans h₁.2.2.1).trans hc.1
  have hb := (h₂.2.2.2.trans h₁.2.2.2).trans hc.2
  change (c.first u).good at hf
  change (c.second u s).good at hs
  simp only [Reduced.good,Bool.and_eq_true] at hf hs
  obtain ⟨h₃,he⟩ := view_open hd hf.1.1.1 hs.1.1.1 hs.1.1.2 hs.1.2 ha hb
    (s := s) (u := u) h
  refine ⟨?_,he,ha,hb⟩
  simp only [Six.keep,ho,Bool.true_and]
  simp only [Reduced.good,Bool.and_eq_true]
  exact ⟨⟨hf,hs⟩,h₃⟩

