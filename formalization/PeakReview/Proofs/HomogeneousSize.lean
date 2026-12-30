module

public import PeakReview.Proofs.Powers
public import PeakReview.Proofs.SignBit

/-! Homogeneity and coefficient budgets for arithmetic on simplex forms. -/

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

structure Hom (p : SP n) (d m : ℕ) : Prop where
  degree : has p fun e => ∑ i, e i = d
  size : mass p.terms ≤ m

namespace Hom

variable {d r m : ℕ}

theorem mono (h : Hom p d m) (hm : m ≤ k) : Hom p d k := ⟨h.degree,h.size.trans hm⟩

theorem add (hp : Hom p d m) (hq : Hom q d k) : Hom (p+q) d (m+k) :=
  ⟨hp.degree.add hq.degree,(mass_add ..).trans (Nat.add_le_add hp.size hq.size)⟩

theorem neg (hp : Hom p d m) : Hom (-p) d m :=
  ⟨hp.degree.neg,(mass_neg p).le.trans hp.size⟩

theorem sub (hp : Hom p d m) (hq : Hom q d k) : Hom (p-q) d (m+k) := hp.add hq.neg

theorem mul (hp : Hom p d m) (hq : Hom q r k) : Hom (p*q) (d+r) (m*k) := by
  refine ⟨hp.degree.mul hq.degree ?_,(mass_mul ..).trans (Nat.mul_le_mul hp.size hq.size)⟩
  intro u v hu hv
  simp only [Pi.add_apply,Finset.sum_add_distrib,hu,hv]

theorem scale (hp : Hom p d m) (c : ℤ) : Hom (SP.byInt c p) d (c.natAbs*m) := by
  refine ⟨hp.degree.byInt c,?_⟩
  rw [mass_byInt]
  exact Nat.mul_le_mul_left _ hp.size

theorem unit (hp : Hom p d m) {c : ℤ} (h : c.natAbs ≤ 1) : Hom (SP.byInt c p) d m :=
  (hp.scale c).mono ((Nat.mul_le_mul_right _ h).trans (one_mul _).le)

theorem ite {P : Prop} [Decidable P] (hp : Hom p d m) (hq : Hom q d m) :
    Hom (if P then p else q) d m := by split <;> assumption

theorem zero (d m : ℕ) : Hom (0 : SP n) d m := by
  change Hom (SP.const 0) _ _
  constructor
  · simp [SP.const,has]
  simp [mass,SP.const]

theorem num (c : ℕ) : Hom (OfNat.ofNat c : SP n) 0 c := by
  change Hom (SP.const (c:ℤ)) _ _
  constructor
  · simp [SP.const,has]
  simp [mass,SP.const]

theorem linear (s : Simplex n) (f : HVec n) :
    Hom (linearSP s f) 1 (((List.finRange n).map fun i => (hdProd f (s i)).natAbs).sum) := by
  unfold linearSP
  constructor
  · intro a ha _
    obtain ⟨b,hb,_,he⟩ := power_source _ ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    rw [←he]
    simp
  refine (mass_collect _).trans ?_
  simp [mass,Function.comp_def]

theorem input (s : Simplex n) (i : Fin n) :
    Hom (inputs s i) 1 (((List.finRange n).map fun j => (s j i).natAbs).sum) := by
  have h (j : Fin n) : hdProd (atom i) (s j) = s j i := by exact_mod_cast atoms (s j) i
  simpa only [inputs,h] using linear s (atom i)

theorem fourth (h : Hom p 4 m) (hr : reduced p) : p.fourth = true := by
  apply List.all_eq_true.mpr
  intro a ha
  exact beq_iff_eq.mpr ((List.sum_ofFn).trans (h.degree _ ha (hr.2 _ ha)))

end Hom

