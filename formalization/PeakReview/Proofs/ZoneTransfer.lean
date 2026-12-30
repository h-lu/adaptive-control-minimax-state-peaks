module

public import PeakReview.Proofs.ZoneData

/-! The auxiliary choices are nonpositive on their original domains. The equality multiplier has either sign. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

variable {z : SecKey} {w : SectionData} {i j : Fin 2} {g p q x y : ℝ}

def extras (z : SecKey) (w : SectionData) : List ℝ :=
  let J := 2*w.p-w.q*(w.x+w.y-2*w.p)
  let R := sectionRadius z w z.row
  if z.family = .large then [2+2*w.p-w.x-w.y,J,w.k*w.p*J]
  else if z.family = .wide ∧ z.special = false then
    [2*w.k*w.p^2*w.b*(2+4/w.p-2*w.q/w.p^2-R),2*w.k*w.p*w.b*(6-R)]
  else []

theorem auxiliary (z : SecKey) (w : SectionData) (c : ℕ) :
    sectionAux z w c = if c = 0 then some 0 else if c = 1 then none else (extras z w)[c-2]? :=
  rfl

theorem Data.large (d : Data z w) (h : z.family = .large) :
    w.p/2 ≤ w.q ∧ w.q ≤ w.p ∧ w.h z ≤ w.k ∧ 2*w.p ≤ 1+w.k-w.h z ∧
      2+2*w.p ≤ w.x+w.y ∧ 2*w.p ≤ w.q*(w.x+w.y-2*w.p) := by
  simpa only [domain,h] using d.region

theorem Data.capped (d : Data z w) (h : z.family = .capped) :
    w.p ≤ 1/2 ∧ 1 ≤ w.k+w.p ∧ max w.x w.y ≤ w.total-2*w.p := by
  simpa only [domain,h] using d.region

theorem Data.full (d : Data z w) (h : z.family = .full) : w.p ≤ w.q := by
  simpa only [domain,h] using d.region

theorem Data.wide (d : Data z w) (h : z.family = .wide) :
    w.p ≤ w.q ∧ 2+2/w.q < sectionRadius z w z.row := by
  simpa only [domain,h] using d.region

theorem tangent (hp : 0 < p) (hq : 0 < q) : 2+4/p-2*q/p^2 ≤ 2+2/q := by
  field_simp
  nlinarith [sq_nonneg (p-q)]

theorem Data.nonpositive (d : Data z w) (hg : g ∈ extras z w) : g ≤ 0 := by
  dsimp only [extras] at hg
  split at hg
  · next h =>
    obtain ⟨_,_,_,_,hu,hJ⟩ := d.large h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl
    · linarith
    · exact sub_nonpos.mpr hJ
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos d.k d.p).le (sub_nonpos.mpr hJ)
  split at hg
  · next h =>
    obtain ⟨hp,hR⟩ := d.wide h.1
    have hq := d.p.trans_le hp
    have h₁ : (6:ℝ) ≤ 2+2/w.q := by
      have : 4 ≤ 2/w.q := (le_div_iff₀ hq).mpr (by linarith [d.q])
      linarith
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (mul_pos zero_lt_two d.k).le (sq_nonneg _)) d.b.1)
        (sub_nonpos.mpr ((tangent d.p hq).trans hR.le))
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_pos (mul_pos zero_lt_two d.k) d.p).le d.b.1)
      (sub_nonpos.mpr (h₁.trans hR.le))
  contradiction

theorem transfer : Claim.transfer := by
  intro z w h
  have d := data h
  refine ⟨d.zero,d.left,d.right,fun c g hg => ?_⟩
  rw [auxiliary] at hg
  split at hg
  · rw [←Option.some.inj hg]
  split at hg
  · contradiction
  exact d.nonpositive (List.mem_of_getElem? hg)

