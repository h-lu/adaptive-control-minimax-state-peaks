module

public import PeakReview.Proofs.BaseLoss

/-! On every closed response interval the affine endpoint descriptors recover the actual min/max values. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

open Poly

variable {z : SecKey} {w : SectionData} {b : SecBase} {i : Fin 2}
  {p q u : Vec 5} {C D : DomainCell 5} {L K : List LF} {f g lo hi : LF} {r : RowRange}

variable {k : Fin 3} {t : ℝ}

def rowLimit (z : SecKey) (w : SectionData) (i : Fin 2) :=
  if z.σ < 0 ∧ z.zone ≠ 0 ∧ i = z.row then min w.u w.v else 0

def resN (C : DomainCell 5) (lo hi : LF) := bound C lo hi (hscale 2 lp) (hscale 4 lp)
def resM (C : DomainCell 5) (lo hi : LF) := bound C lo hi (hscale 2 lk) (hscale 4 lk)
def resH (C : DomainCell 5) (lo hi : LF) := bound C lo hi (short C) (hscale 2 (short C))

def resNoise (C : DomainCell 5) (k : Fin 3) (lo hi x : LF) :=
  if k = 2 then resH C lo hi x-resM C lo hi x else resN C lo hi x

def resMu (C : DomainCell 5) (k : Fin 3) (lo hi x : LF) :=
  if k = 1 then resH C lo hi x-resN C lo hi x else resM C lo hi x

theorem Bracket.values (h : Bracket C w.base z.zone r lo hi)
    (hb : BaseCell w.base q C) (hh : Halved q C z.zone) (d : Data z w)
    (he : form r.limit w.base = rowLimit z w i) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    z.atResponse w i (sample w.base lo hi t id) =
      ![sample w.base lo hi t (resNoise C z.zone lo hi),
        sample w.base lo hi t (resMu C z.zone lo hi),sample w.base lo hi t (charge C lo hi r.limit)] := by
  have hn : 0 ≤ form r.limit w.base := by
    rw [he,rowLimit];split
    · exact le_min d.u.1 d.v.1
    exact le_rfl
  rw [h.loss ht hn,he]
  unfold resNoise resMu resN resM resH
  simp only [SecKey.atResponse,rowLimit]
  by_cases hk : z.zone = 2
  · have h' : z.zone ≠ 1 := by omega
    have h₀ : z.zone ≠ 0 := by omega
    simp only [ite_eq_left hk,ite_eq_right h',sample_sub,h.high hb hh ht h₀,h.mu ht h']
  by_cases h' : z.zone = 1
  · have h₀ : z.zone ≠ 0 := by omega
    simp only [ite_eq_left h',ite_eq_right hk,sample_sub,h.high hb hh ht h₀,h.noise ht hk]
  simp only [ite_eq_right h',ite_eq_right hk,h.noise ht hk,h.mu ht h']

theorem descriptors_on (h : Bracket C w.base z.zone r lo hi)
    (hb : BaseCell w.base q C) (hh : Halved q C z.zone) (d : Data z w)
    (he : form r.limit w.base = rowLimit z w i)
    (ha : form lo w.base ≤ w.response i) (hb' : w.response i ≤ form hi w.base) :
    responseOn z w i (descriptors C z.zone lo hi r.limit) := by
  simp only [responseOn,←at_form]
  exact ⟨ha,hb',fun _ ht => h.values hb hh d he ht⟩

