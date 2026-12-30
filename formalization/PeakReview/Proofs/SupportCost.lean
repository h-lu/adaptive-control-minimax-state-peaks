module

public import PeakReview.Proofs.SlabCut

/-! Common bounds for unpaired and paired support costs in normalized units. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


variable {R S p q a b r s : ℝ} {k j f l : ℤ} {pos : Bool}


variable {y m : ℤ} {d z C : ℝ}

structure SlabCost (C p q d z a b : ℝ) : Prop where
  box : C ≤ a*p+b*(1-p)+1/1024
  top : C ≤ 1+1/1024
  left : q*C ≤ z*p+b*d+1/1024
  right : (1-q)*C ≤ z*(1-p)+a*d+1/1024

theorem slab_cost (hp : View P R p) (hq : View Q S q)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hy : 0 ≤ y) (h : M₀/(R*S)*y ≤ d+1/4096)
    (ha : Charge k a) (hb : Charge j b) (hm : 0 ≤ m) (hz : (m:ℝ)/S ≤ z+1/100000)
    (hc : C ≤ f/R + 1/8192) (hf : f ≤ slabBound N₀ 1 P Q y m k j) :
    SlabCost C p q d z a b := by
  obtain ⟨hu,hx,hw⟩ := slab_cut P Q y m k j
  have h₁ := (Int.cast_le (R := ℝ) |>.mpr (hf.trans hu)).trans (box_estimate hp ha hb)
  have h₂ : (f:ℝ) ≤ R :=
    (show (f:ℝ) ≤ size P by
      unfold size;exact_mod_cast hf.trans (hu.trans (boxCap P hp.x.hi hp.y.hi ha.bound hb.bound))).trans
        hp.total
  have hr := hp.pos
  have ht : C ≤ 1+1/1024 := by linarith only [hc,(div_le_one hr).mpr h₂]
  have ht' : C ≤ 2 := by linarith only [ht]
  refine ⟨?_,ht,slab_axis hp.large hq.pos hp.p1 hq.p1 hp.x hq.x hd hd' hy h hb hm hz hc ht'
    (fun hh => hf.trans (hx hh)),slab_axis hp.large hq.pos (by linarith only [hp.p0])
    (by linarith only [hq.p0]) hp.y hq.y hd hd' hy h ha hm hz hc ht'
    (fun hh => hf.trans (hw hh))⟩
  apply hc.trans
  field_simp;linarith only [h₁,hp.large]

theorem simple_cost (hp : View P R p) (hq : View Q S q)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (he : measured I R S d) (hm : 0 ≤ m)
    (hc : C ≤ f/R + 1/8192) (hf : f ≤ slabBound N₀ 1 P Q I.hi m N₀ N₀) :
    SlabCost C p q d (m/S) 1 1 :=
  slab_cost hp hq hd hd' he.2.1 he.2.2.hi Charge.unit Charge.unit hm
    (by linarith) hc hf

theorem half_width (hS : 524288 ≤ S) (m g : ℤ) :
    (((m-g/2:ℤ):ℝ)/S) ≤ (2*((m:ℝ)/S)-(g:ℝ)/S)/2 + 1/100000 := by
  have hs : 0 < S := by linarith
  rw [Int.cast_sub];field_simp
  linarith only [downTwo g,hS]

theorem half_cost (hp : View P R p) (hq : View Q S q)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (he : measured I R S d)
    (ha : Action A a) (hb : Action B b)
    (hm : 0 ≤ m-k/2) (hc : C/2 ≤ f/R + 1/8192)
    (hf : f ≤ slabBound N₀ 1 P Q I.hi (m-k/2) (N₀-A.lo/2) (N₀-B.lo/2)) :
    SlabCost (C/2) p q d ((2*((m:ℝ)/S)-(k:ℝ)/S)/2) (1-a/2) (1-b/2) :=
  slab_cost hp hq hd hd' he.2.1 he.2.2.hi ha.half_cost hb.half_cost hm
    (half_width hq.large m k) hc hf

