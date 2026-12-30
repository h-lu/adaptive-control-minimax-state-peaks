module

public import PeakReview.Proofs.SecBudget

/-! Check all degrees and absolute coefficient bounds before specialization of q and the signed endpoint. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

variable {z : SecKey} {s : Simplex 5} {first Y : EndpointPoly} {x : Poly5}

theorem times_le {a : ℤ} {d r t : ℕ} {p : Poly5} (h : a.natAbs ≤ r) (hp : Hom p d t) :
    Hom (SP.byInt a p) d (r*t) := (hp.scale a).mono (Nat.mul_le_mul_right _ h)

set_option maxHeartbeats 1200000 in
theorem polar_size (z : SecKey) (alt : Bool) (hs : inputOk s = true)
    (hf : Ends first) (hy : Ends Y) (hx : Hom x 1 256) :
    Bundle (polarize z alt s first Y x) 64 := by
  let p := inputs s 0
  let k := inputs s 1
  let u := inputs s 2
  let v := inputs s 3
  let t := inputs s 4
  have hp := inputs_ok hs 0
  have hk := inputs_ok hs 1
  have hu := inputs_ok hs 2
  have hv := inputs_ok hs 3
  have ht := inputs_ok hs 4
  have h₂ := Hom.num (n := 5) 2
  have h₄ := Hom.num (n := 5) 4
  have h₈ := Hom.num (n := 5) 8
  have ha := (hu.add (hv.unit (unit_σ z))).unit (unit_e z)
  have hka := (hk.mul ha).ite (P := z.row = 0) ((hu.mul ht).mono (by decide))
  let r := if z.row = 0 then first.loss else Y.loss
  let d := if alt then (r,(0 : Poly5)) else (0,r)
  have hr : Hom r 1 256 := hf.loss.ite hy.loss
  have hdx : Hom d.1 1 256 := by unfold d; split; exact hr; exact Hom.zero ..
  have hdy : Hom d.2 1 256 := by unfold d; split; exact Hom.zero ..; exact hr
  let A₀ := SP.byInt (-z.e*z.τ*z.σ*z.ε) (v*Y.x*t)
  let A₁ := SP.byInt (z.e*z.τ) (k*p)
  let B₀ := SP.byInt (-z.τ*z.σ) (v*x*t)
  let B₁ := SP.byInt z.τ (p*t)
  let side := if z.row = 0 then (A₀,A₁) else (B₀,B₁)
  have hA₀ : Hom A₀ 3 (256^3) := ((hv.mul hy.v).mul ht).unit
    (combine_signs (combine_signs (combine_signs (negate_sign (unit_e z))
      (unit_τ z)) (unit_σ z)) (unit_ε z))
  have hA₁ : Hom A₁ 2 (256^2) :=
    (hk.mul hp).unit (combine_signs (unit_e z) (unit_τ z))
  have hB₀ : Hom B₀ 3 (256^3) := ((hv.mul hx).mul ht).unit
    (combine_signs (negate_sign (unit_τ z)) (unit_σ z))
  have hB₁ : Hom B₁ 2 (256^2) := (hp.mul ht).unit (unit_τ z)
  have h₀ : Hom side.1 3 (256^3) := by unfold side; split; exact hA₀; exact hB₀
  have h₁ : Hom side.2 2 (256^2) := by unfold side; split; exact hA₁; exact hB₁
  have hr₀ := (((((hk.mul ha).mul hf.noise).add ((hu.mul ht).mul hy.noise)).mul hx).add
    (hf.mu.mul hA₀)).add (hy.mu.mul hB₀)
  have hr₁ := (hf.mu.mul hA₁).add (hy.mu.mul hB₁)
  have hd₀ := (((h₂.mul hka).mul (hv.sub hdx)).mul hx).add
    ((h₂.mul (hu.sub hdy)).mul h₀)
  have hd₁ := (h₂.mul (hu.sub hdy)).mul h₁
  have hc₀ := (((h₄.mul hk).mul hp).mul ht).mul ht
  have hc₁ := (h₂.mul hp).mul ((((h₂.mul hk).mul ht).sub (hk.mul ha)).sub (hu.mul ht))
  have htr := (h₂.mul hp).mul ((((hk.mul ha).mul hx).unit (unit_e z)).sub
    (((hu.mul hy.v).mul ht).unit (unit_ε z)))
  refine ⟨⟨((times_le (nu_le z) (hc₀.sub hr₀)).add hd₀).mono (by decide),
    (times_le (nu_le z) hc₁).mono (by decide),
    (hd₁.sub (times_le (nu_le z) hr₁)).mono (by decide)⟩,
    (times_le (dr_le z) (hka.mul hp)).mono (by decide),htr.mono (by decide),
    (((h₂.neg.mul hk).mul hp).mul hp).mono (by decide),?_⟩
  intro a haa
  dsimp only [polarize] at haa
  split at haa
  · have hgap := ((h₂.mul (ht.add hp)).sub hx).sub hy.v
    have hhead := (h₂.mul hp).mul ht
    have htail := ((h₂.mul hp).sub hx).sub hy.v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at haa
    rcases haa with rfl|rfl|rfl
    · exact ⟨(((hgap.mul ht).mul ht).mul ht).mono (by decide),Hom.zero ..,Hom.zero ..⟩
    · exact ⟨((hhead.mul ht).mul ht).mono (by decide),
        ((htail.mul ht).mul ht).mono (by decide),Hom.zero ..⟩
    exact ⟨((hhead.mul hk).mul hp).mono (by decide),
      ((htail.mul hk).mul hp).mono (by decide),Hom.zero ..⟩
  split at haa
  · have hW : Ends (if z.row = 0 then first else Y) := by split <;> assumption
    have hlow := (((h₄.mul hp).mul hu).mul ht).sub
      (((hu.mul hW.noise).sub ((hv.mul hW.mu).unit (combine_signs (unit_τ z) (unit_σ z)))).mul hx)
    have hslope := (hp.mul hW.mu).unit (unit_τ z)
    have hadd := (((h₈.mul hp).mul hu).mul ht).mul ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at haa
    rcases haa with rfl|rfl
    · exact ⟨((hp.mul hlow).add hadd).mono (by decide),
        (((h₄.neg.mul hu).mul ht).mul ht).mono (by decide),
        (hp.neg.mul hslope).mono (by decide)⟩
    exact ⟨((hlow.mul ht).add hadd).mono (by decide),Hom.zero ..,
      (ht.neg.mul hslope).mono (by decide)⟩
  contradiction

