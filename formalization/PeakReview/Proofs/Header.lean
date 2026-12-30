module

public import PeakReview.Proofs.Column

/-! Restore the q and signed projection coefficients in a single tested row. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

variable {z : SecKey} {w : SectionData} {i j : Fin 2} {g p q x y : ℝ}

variable {m : Multiplier} {s : Simplex 5} {root : SectionRoot} {v : Vec 5}
  {a b : Polarized} {t r : ℝ} {d ss : ℤ} {Q : Poly5}

def linear (v : Vec 5) (q r : ℝ) (a : LinearQ) :=
  a.base.value v + q*a.dq.value v + r*a.ds.value v

def score (m : Multiplier) (v : Vec 5) (q r t : ℝ) (a : Polarized) :=
  cost m (linear v q r a.aim + t*a.dr.value v)
    (a.transfer.value v + r*a.step.value v) (side m a.extra (linear v q r))

def cleared (Q : Poly5) (d ss : ℤ) (a : LinearQ) :=
  SP.byInt d a.base+Q*(a.dq+SP.byInt ss a.ds)

def row (Q : Poly5) (d ss : ℤ) (a : Polarized) :=
  (cleared Q d ss a.aim+Q*SP.byInt |ss| a.dr) ::
  (SP.byInt d a.transfer+SP.byInt ss (Q*a.step)) :: a.extra.map (cleared Q d ss)

def headers (root : SectionRoot) (s : Simplex 5) :=
  [(SP.byInt root.lower.1 (inputs s 0),root.lower.2),(inputs s 4,(2 : ℤ))]

def block (z : SecKey) (root : SectionRoot) (s : Simplex 5) (alt : Bool) (j i k : Fin 2) :=
  polarize z alt s (atVertexForms s (root.xx i)) (atVertexForms s (root.yy j))
    (atVertexForms s (root.xx k)).x

def triple (z : SecKey) (root : SectionRoot) (s : Simplex 5) (alt : Bool) (j : Fin 2) :=
  let f := block z root s alt j
  [f 0 0,f 1 1,(f 0 1).plus (f 1 0)]

theorem listed {alt : Bool} (ha : a ∈ triple z root s alt j)
    (hs : ss ∈ z.projections) (hd : (Q,d) ∈ headers root s) :
    row Q d ss a ∈ sectionForms z root alt s := by
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_flatMap.mpr ⟨a,ha,
    List.mem_flatMap.mpr ⟨ss,hs,List.mem_map.mpr ⟨(Q,d),hd,rfl⟩⟩⟩⟩

theorem linear_cleared (a : LinearQ) (ss : ℤ) (hQ : Q.value v = d*q) :
    (cleared Q d ss a).value v = d*linear v q (ss*q) a := by
  simp only [cleared,Sparse.add,Sparse.byInt,Sparse.mul,hQ,linear]
  ring

theorem Accepted.endpoint (h : Accepted z root s m) (hv : ∀ i, 0 ≤ v i)
    (ha : a ∈ triple z root s m.alternate j)
    (hs : ss ∈ z.projections) (hh : (Q,d) ∈ headers root s)
    (hQ : Q.value v = d*q) (hd : 0 < d) :
    useCol m a.extra.length ∧ 0 ≤ score m v q (ss*q) (|(ss:ℝ)| * q) a := by
  have ht := h.tests _ (listed ha hs hh)
  obtain ⟨hc,hn⟩ := h.combine hv ht
  rw [List.length_map] at hc
  refine ⟨hc,?_⟩
  rw [side_map] at hn
  have he : side m a.extra (fun u => (cleared Q d ss u).value v) =
      d*side m a.extra (linear v q (ss*q)) := side_scale m _ (fun u => linear_cleared u ss hQ)
  simp only [he,Sparse.add,Sparse.mul,Sparse.byInt,hQ,linear_cleared a.aim ss hQ,
    Int.cast_abs] at hn
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < d by exact_mod_cast hd)
  unfold score cost
  unfold cost at hn
  linarith only [hn]

theorem linear_add (v : Vec 5) (q r : ℝ) (x y : LinearQ) :
    linear v q r (x.plus y) = linear v q r x + linear v q r y := by
  simp only [linear,LinearQ.plus,Sparse.add]
  ring

theorem score_add (m : Multiplier) (v : Vec 5) (q r t : ℝ) (hl : a.extra.length = b.extra.length) :
    score m v q r t (a.plus b) = score m v q r t a + score m v q r t b := by
  simp only [score,Polarized.plus,cost,Sparse.add,linear_add,
    side_zip m hl LinearQ.plus _ (linear_add v q r)]
  ring

