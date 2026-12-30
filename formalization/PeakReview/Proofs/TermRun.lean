module

public import PeakReview.Proofs.TermCuts
public import PeakReview.Proofs.CutPair

/-! The common signed frame on an actual three-action block, including its final survival cut. -/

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

theorem toTerminal : Claim.toTerminal := by
  intro r hr t k ht hu hs i f hf g hg
  obtain ⟨ε,a,b,h,ha,hb,hd⟩ := orient i (gap (normRow r.D f) (normRow r.D g))
  let R := frame i ε
  let q := 1/r.D
  let X := q • R (r.x (k+1))
  let Y := R (r.x (k+2))
  let L := nextRows r k i ε
  let p := rot i ε 0 (ave (normRow r.D f) (normRow r.D g))
  let l := rot i ε 1 (normRow r.D (r.A (other i)))
  obtain ⟨d,hRange,hlarge,hfirst⟩ := route hr ht hu hs
  have hw := prev_wait hu hs
  obtain ⟨S,hs₀,hs₁,hs₂⟩ := start_rows hr ht hu hw h i
  obtain ⟨ha₀,hL,hc,hc'⟩ := next_cut hr ht hu hw h i
  have hp : pairIn (centeredCut L X (q^2 • Y) (q^2) 0) p (planePair a b) :=
    Cuts.moved (axes_pair h hd hf hg) (hc' 0)
  have hl : l ∈ centeredCut L X (q^2 • Y) (q^2) 1 :=
    hc' 1 (axes_other i ε _ (Blocks.retained hr _ (other i)))
  obtain ⟨u,hu'⟩ := Cuts.pick_opposite (hL 0).1 (hL 0).2.1 X p
  obtain ⟨v,hv⟩ := Cuts.pick_opposite (hL 1).1 (hL 1).2.1 X l
  let w : Later := ⟨R (r.Z k),R (r.x k),X,q,a,b,S,active r k i ε,L,p,l,u,v⟩
  have hz : range d q (R (r.Z k)) (R (r.x k)) := by
    simpa only [range,R,sup h,sum h] using hRange
  have hx : q ≤ ‖X‖ := by
    have hq : 0 < q := (qrange hr).1
    rw [show X = q • frame i ε (r.x (k+1)) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hq,sup h]
    exact le_mul_of_one_le_right hq.le (centered (hu.2 _ (by omega) (by omega))).2.le
  refine ⟨ε,d,w,h,⟨hz,hx,ha,hb,hs₀,ha₀,hL,hs₁,hc,?_,(Cuts.cut_pair hp).1,hl.1,
    Cuts.cut_radius hp,hu',hv⟩,hlarge,rfl,rfl,rfl,rfl,⟨hp,hl⟩,axes_gap h (pos hr) hd _⟩
  exact fun hne => hs₂ (hfirst hne).1 (hfirst hne).2

