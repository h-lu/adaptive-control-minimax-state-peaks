module

public import PeakReview.Proofs.HomogeneousSize

/-! Every pivot polynomial in a bounded simplex is quartic with a bounded sum of absolute coefficients. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

namespace Pack

variable {B : ℕ} {w : Expn n} {l : List (TermZ n)} {k : ℕ}

namespace Quartic

variable {c : PivotCase} {ep : EndCase} {s : Simplex 4} {j : Fin 64}

def fits (s : Simplex 4) : Bool :=
  (List.finRange 4).all fun i => decide (((List.finRange 4).map fun j => (s j i).natAbs).sum ≤ 64)

theorem sized (hs : fits s = true) (i : Fin 4) : Hom (inputs s i) 1 64 :=
  (Hom.input s i).mono (of_decide_eq_true (List.all_eq_true.mp hs _ (List.mem_finRange i)))

def atEdge (ep : EndCase) (a b u : SP 4) : SP 4 × SP 4 × SP 4 :=
  match ep.kind with
  | .zero => (b,0,-a)
  | .one => (b,b,SP.byInt ep.sig u-a)
  | .right => (u,SP.byInt ep.sig (a+b),u)
  | .left => (u,SP.byInt ep.sig (a-b),-u)
  | .center => (u,SP.byInt ep.sig a,0)

theorem edge_bound {a b u : SP 4} (ha : Hom a 1 64) (hb : Hom b 1 64) (hu : Hom u 1 64)
    (hs : ep.sig.natAbs ≤ 1) :
    Hom (atEdge ep a b u).1 1 64 ∧ Hom (atEdge ep a b u).2.1 1 128 ∧
    Hom (atEdge ep a b u).2.2 1 128 := by
  unfold atEdge
  cases ep.kind
  · exact ⟨hb,Hom.zero ..,ha.neg.mono (by decide)⟩
  · exact ⟨hb,hb.mono (by decide),(hu.unit hs).sub ha⟩
  · exact ⟨hu,(ha.add hb).unit hs,hu.mono (by decide)⟩
  · exact ⟨hu,(ha.sub hb).unit hs,hu.neg.mono (by decide)⟩
  · exact ⟨hu,(ha.unit hs).mono (by decide),Hom.zero ..⟩

theorem bit (j : Fin 64) (k : ℕ) : (cornerBit j.val k).natAbs ≤ 1 := by
  unfold cornerBit
  split <;> decide

theorem sides {a b t u : SP 4} (ha : Hom a 1 64) (hb : Hom b 1 64)
    (ht : Hom t 1 64) (hu : Hom u 1 64) (c : PivotCase) (ep : EndCase) (j : Fin 64) :
    let sg := fun k => cornerBit j.val k
    let atEnd := fun k => SP.byInt (sg k) (n := 4)
    let h := if c = .twoMinusS then (if sg 5 < 0 then b-a else t)
             else atEnd 5 (if c.first then t-a else t)
    let m := if c = .twoMinusS ∧ 0 < sg 4 * ep.side then 0
             else atEnd 4 (if c.first then t-b else t)
    let w := if c = .twoMinusS then (if 0 < sg 1 then 0 else -t)
             else atEnd 1 (if c.first then t-u else t)
    Hom h 1 128 ∧ Hom m 1 128 ∧ Hom w 1 128 := by
  have h := ht.mono (k := 128) (by decide)
  exact ⟨((hb.sub ha).ite h).ite (((ht.sub ha).ite h).unit (bit j 5)),
    (Hom.zero ..).ite (((ht.sub hb).ite h).unit (bit j 4)),
    ((Hom.zero ..).ite h.neg).ite (((ht.sub hu).ite h).unit (bit j 1))⟩

set_option maxHeartbeats 1500000 in
theorem bounded (hs : fits s = true) (he : ep.sig.natAbs ≤ 1) (c : PivotCase) (j : Fin 64) :
    Hom (pivotForm c ep (inputs s) j) 4 (2^38) ∧ reduced (pivotForm c ep (inputs s) j) := by
  have ha := sized hs 0
  have hb := sized hs 1
  have hu := sized hs 2
  have ht := sized hs 3
  obtain ⟨hd,hp,hk⟩ := edge_bound ha hb hu he
  obtain ⟨hh,hm,hw⟩ := sides ha hb ht hu c ep j
  have ht' := ht.mono (k := 128) (by decide)
  have hE := (ht'.ite (P := c.first) (ht.sub ha)).unit (bit j 3)
  have hF := (ht'.ite (P := c.first) (ht.sub hb)).unit (bit j 2)
  have hY := (ht'.ite (P := c.first) (ht.sub hu)).unit (bit j 0)
  have h₂ := Hom.num (n := 4) 2
  have h₄ := Hom.num (n := 4) 4
  have hC := (h₂.mul ht).sub (hb.ite (P := c.first) ha)
  have hL := ((((hh.mul hF).sub (hm.mul hE)).mul (hu.unit he)).add
    (((ha.mul hF).sub (hb.mul hE)).mul hw)).add (((hb.mul hh).sub (ha.mul hm)).mul hY)
  have hθ := ((hh.mul hd).add (hm.mul hk)).add (hw.mul hp)
  have hS := (((hF.sub hC).mul hd).sub (hm.mul hk)).sub (hw.mul hp)
  have hP := (ha.mul hθ).add (hb.mul (((hE.mul hd).add (hF.mul hk)).add (hY.mul hp)))
  have hM := (((h₂.mul ht).mul ht).mul ht).add (hL.ite (P := c.plus) hL.neg)
  have hG := ((h₄.mul hM).mul hd).sub (((h₂.mul hS).mul ht).mul ht)
  cases c
  · exact ⟨(hG.sub (ht.mul hP)).mono (by decide),reduced_sub ..⟩
  · exact ⟨hG.mono (by decide),reduced_sub ..⟩
  · exact ⟨(hG.sub ((h₂.mul ht).mul hP)).mono (by decide),reduced_sub ..⟩
  · exact ⟨(hG.sub ((h₂.mul ht).mul hP)).mono (by decide),reduced_sub ..⟩
  · exact ⟨(hG.sub ((hb.mul (ht.sub hu)).mul ((ht.mul hd).add hθ))).mono (by decide),
      reduced_sub ..⟩
  dsimp only [pivotForm]
  split
  · exact ⟨(hG.add ((h₂.mul (ht.sub hb)).mul hP)).mono (by decide),reduced_add ..⟩
  exact ⟨hG.mono (by decide),reduced_sub ..⟩

