module

public import PeakReview.Proofs.RealRows

/-! Read the objective, equality, and every auxiliary column at a represented homogeneous base. -/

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

variable {X Y : EndpointPoly} {alt : Bool}

theorem read_equality (hv : ∀ i, w.base i = ∑ j, v j*(s j i:ℝ))
    (alt : Bool) (z : SecKey) (X Y : EndpointPoly) (x : Poly5) :
    let u := polarize z alt s X Y x
    u.transfer.value v + w.s*u.step.value v = equality z w (eval v Y).x (x.value v) := by
  simp [polarize,equality,eval,Sparse.num 2,input_value hv,SectionData.base,SectionData.a]
  ring

set_option maxHeartbeats 1000000 in
theorem read_objective (hv : ∀ i, w.base i = ∑ j, v j*(s j i:ℝ))
    (alt : Bool) (z : SecKey) (X Y : EndpointPoly) (x : Poly5) :
    let u := polarize z alt s X Y x
    linear v w.q w.s u.aim + |w.s| * u.dr.value v =
      objective z w alt (eval v X) (eval v Y) (x.value v) := by
  cases alt <;> by_cases hi : z.row = 0 <;>
    simp [linear,polarize,objective,eval,charges,credit,leftTerm,rightTerm,chosen,factor,
      SectionData.a,hi,Sparse.num 0,Sparse.num 2,Sparse.num 4,input_value hv,
      SectionData.base] <;> ring

theorem read_extra (hv : ∀ i, w.base i = ∑ j, v j*(s j i:ℝ))
    (alt : Bool) (z : SecKey) (X Y : EndpointPoly) (x : Poly5) :
    (polarize z alt s X Y x).extra.map (linear v w.q w.s) =
      extra z w (eval v X) (eval v Y) (x.value v) := by
  by_cases h : z.family = .large
  · simp [polarize,extra,h,eval,linear,Sparse.num 0,Sparse.num 2,input_value hv,
      SectionData.base]; and_intros <;> ring
  by_cases h' : z.family = .wide ∧ z.special = false
  · by_cases hi : z.row = 0 <;>
      simp [polarize,extra,h',hi,linear,eval,low,chosen,rightTerm,Sparse.num 0,Sparse.num 4,
        Sparse.num 8,input_value hv,SectionData.base] <;> constructor <;> ring
  simp only [polarize,extra,ite_eq_right h,ite_eq_right h',List.map_nil]

theorem read_score (hv : ∀ i, w.base i = ∑ j, v j*(s j i:ℝ))
    (m : Multiplier) (z : SecKey) (X Y : EndpointPoly) (x : Poly5) :
    score m v w.q w.s |w.s| (polarize z m.alternate s X Y x) =
      expression z w m (eval v X) (eval v Y) (x.value v) := by
  rw [score,read_objective hv,read_equality hv,expression,←read_extra hv,side_map]
  rfl

