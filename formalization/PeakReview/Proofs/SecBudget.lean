module

public import PeakReview.Proofs.QuarticFive

/-! Uniform coefficient budgets for simplex coordinates, response endpoints and each component of the polarized forms. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

abbrev cap (r d : ℕ) := r * 256^d

structure Ends (x : EndpointPoly) : Prop where
  v : Hom x.x 1 256
  noise : Hom x.noise 1 256
  mu : Hom x.mu 1 256
  loss : Hom x.loss 1 256

structure Aff (a : LinearQ) (r : ℕ) : Prop where
  main : Hom a.base 4 (cap r 4)
  dq : Hom a.dq 3 (cap r 3)
  ds : Hom a.ds 3 (cap r 3)

structure Bundle (p : Polarized) (r : ℕ) : Prop where
  aim : Aff p.aim r
  dr : Hom p.dr 3 (cap r 3)
  transfer : Hom p.transfer 4 (cap r 4)
  step : Hom p.step 3 (cap r 3)
  extra : ∀ a ∈ p.extra, Aff a r

variable {s : Simplex 5} {z : SecKey} {u : Response} {root : SectionRoot}
  {m : Multiplier} {a b : LinearQ} {p q : Polarized}

def inputOk (s : Simplex 5) :=
  (List.finRange 5).all fun i => decide (((List.finRange 5).map fun j => (s j i).natAbs).sum ≤ 256)
def linearOk (s : Simplex 5) (f : LF) :=
  decide (((List.finRange 5).map fun j => (hdProd f (s j)).natAbs).sum ≤ 256)
def endpointOk (s : Simplex 5) (u : Response) :=
  linearOk s u.v && linearOk s u.noise && linearOk s u.mu && linearOk s u.loss
def small (root : SectionRoot) (s : Simplex 5) :=
  inputOk s && decide (root.lower.1.natAbs ≤ 8 ∧ root.lower.2.natAbs ≤ 8) &&
    (List.finRange 2).all fun j => endpointOk s (root.xx j) && endpointOk s (root.yy j)

theorem inputs_ok (h : inputOk s = true) (i : Fin 5) : Hom (inputs s i) 1 256 :=
  (Hom.input s i).mono (of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_finRange i)))

theorem ends_ok (h : endpointOk s u = true) : Ends (atVertexForms s u) := by
  simp only [endpointOk,linearOk,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  exact ⟨(Hom.linear s _).mono h₁,(Hom.linear s _).mono h₂,
    (Hom.linear s _).mono h₃,(Hom.linear s _).mono h₄⟩

theorem Aff.plus (ha : Aff a 64) (hb : Aff b 64) : Aff (a.plus b) 128 :=
  ⟨ha.main.add hb.main,ha.dq.add hb.dq,ha.ds.add hb.ds⟩

theorem Aff.double (ha : Aff a 64) : Aff a 128 :=
  ⟨ha.main.mono (by decide),ha.dq.mono (by decide),ha.ds.mono (by decide)⟩

theorem Bundle.double (hp : Bundle p 64) : Bundle p 128 :=
  ⟨hp.aim.double,hp.dr.mono (by decide),hp.transfer.mono (by decide),
    hp.step.mono (by decide),fun a ha => (hp.extra a ha).double⟩

theorem Bundle.plus (hp : Bundle p 64) (hq : Bundle q 64) : Bundle (p.plus q) 128 := by
  refine ⟨hp.aim.plus hq.aim,hp.dr.add hq.dr,hp.transfer.add hq.transfer,hp.step.add hq.step,?_⟩
  intro a ha
  change a ∈ List.zipWith LinearQ.plus p.extra q.extra at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  rw [List.getElem_zipWith]
  exact (hp.extra _ (List.getElem_mem _)).plus (hq.extra _ (List.getElem_mem _))

theorem unit_σ (z : SecKey) : z.σ.natAbs ≤ 1 := by unfold SecKey.σ; split <;> decide
theorem unit_e (z : SecKey) : z.e.natAbs ≤ 1 := by unfold SecKey.e; split <;> decide
theorem unit_ε (z : SecKey) : z.ε.natAbs ≤ 1 := by unfold SecKey.ε; split <;> decide
theorem unit_τ (z : SecKey) : z.τ.natAbs ≤ 1 := by unfold SecKey.τ; split <;> decide

theorem nu_le (z : SecKey) : z.ν.natAbs ≤ 2 := by unfold SecKey.ν; split <;> decide
theorem dr_le (z : SecKey) : (2*(2*z.ν-1)).natAbs ≤ 6 := by
  unfold SecKey.ν; split <;> decide

theorem combine_signs {x y : ℤ} (hx : x.natAbs ≤ 1) (hy : y.natAbs ≤ 1) :
    (x*y).natAbs ≤ 1 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy

theorem negate_sign {x : ℤ} (hx : x.natAbs ≤ 1) : (-x).natAbs ≤ 1 := by simpa

