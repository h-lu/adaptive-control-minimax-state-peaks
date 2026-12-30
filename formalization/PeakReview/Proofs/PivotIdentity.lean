module

public import PeakReview.Proofs.PivotCorner

/-! Clearing the positive denominator in each affine endpoint test gives exactly pivotForm. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Pivot

open Scalar Scalar.Pair

variable {d : Pair} {c : PivotCase} {side : ℤ} {ep : EndCase} {p k a b r u : ℝ}

def cleared (c : PivotCase) (side : ℤ) (a b r u t p k h m e f w y : ℝ) :=
  let cost := 2-(if c.first then b else a)
  let L := (h*f-m*e)*r+(a*f-b*e)*w+(b*h-a*m)*y
  let θ := h*t+m*k+w*p
  let slope := (f-cost)*t-m*k-w*p
  let ps := a*θ+b*(e*t+f*k+y*p)
  let gap := 4*(2+(if c.plus then L else -L))*t-2*slope
  match c with
  | .onePlusL => gap-ps
  | .oneMinusL => gap
  | .twoPlusS | .twoPlusL => gap-2*ps
  | .twoMinusL => gap-b*(1-u)*(t+θ)
  | .twoMinusS => if 0 < side then gap+2*(1-b)*ps else gap

theorem cleared_eq (c : PivotCase) (side : ℤ) (a b r u t p k h m e f w y : ℝ) :
    cleared c side a b r u t (t*p) (t*k) h m e f w y =
      t*scalar a b r (2-(if c.first then b else a)) (signL c) (proj c side b) (ang c b u)
        p k h m e f w y := by
  cases c <;> simp only [scalar,cleared,signL,proj,ang,PivotCase.plus,PivotCase.first,
    ite_true,ite_false,Bool.false_eq_true,reduceCtorEq] <;> (try split_ifs) <;> ring

def read (c : PivotCase) (ep : EndCase) (j : Fin 64) (a b r u : ℝ) (v : ℝ × ℝ × ℝ) :=
  let sg := cornerBit j.val
  cleared c ep.side a b r u v.1 v.2.1 v.2.2
    (atH c a b (sg 5)) (atM c ep.side b (sg 4)) (atFree c a (sg 3)) (atFree c b (sg 2))
    (atW c u (sg 1)) (atFree c u (sg 0))

open Sparse in
theorem evaluate (c : PivotCase) (ep : EndCase) (j : Fin 64) (a b u : ℝ) :
    (pivotForm c ep SP.coord j).value (pt a b u) =
      read c ep j a b (ep.sig*u) u (params ep a b u) := by
  have h₁ : pt a b u 0 = a := rfl
  have h₂ : pt a b u 1 = b := rfl
  have h₃ : pt a b u 2 = u := rfl
  have h₄ : pt a b u 3 = 1 := rfl
  rcases ep with ⟨sg,l,s⟩
  cases c <;> cases l <;>
    simp only [pivotForm,read,params,cleared,atH,atM,atW,atFree,Sparse.add,Sparse.mul,
      Sparse.sub,Sparse.neg,num 0,num 2,num 4,byInt,coord,ite_value,h₁,h₂,h₃,h₄,
      Nat.cast_zero,Nat.cast_ofNat,mul_one,one_mul]

theorem pivotReduction : Claim.pivotReduction := by
  intro B h hz ht hs hf
  obtain ⟨d,c,side,H⟩ := select_probe h hz ht hs hf
  obtain ⟨p,k,he⟩ := H.slide
  obtain ⟨ep,E⟩ := he.named
  obtain ⟨j,hj⟩ := E.corner_bad
  obtain ⟨t,ht',h₀⟩ := E.params_eq
  refine ⟨c,ep,_,j,E.domain,?_⟩
  rw [evaluate,h₀,E.plus,read]
  dsimp only
  rw [cleared_eq]
  exact mul_neg_of_pos_of_neg ht' hj

