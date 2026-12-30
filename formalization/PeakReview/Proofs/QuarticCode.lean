module

public import PeakReview.Proofs.QuarticBounds
public import PeakReview.Proofs.CodeRing

/-! Read the quartic pivot forms at an integer evaluation that separates all degree-four monomials. -/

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

namespace Quartic

variable {c : PivotCase} {ep : EndCase} {s : Simplex 4} {j : Fin 64}

def places : Expn 4 := ![1,5,25,0]

theorem bound {e : Expn 4} (he : ∑ i, e i = 4) : index places e < 101 := by
  rw [Fin.sum_univ_four] at he
  simp [index,places,Fin.sum_univ_four]
  omega

theorem unique {e f : Expn 4} (he : ∑ i, e i = 4) (hf : ∑ i, f i = 4)
    (h : index places e = index places f) : e = f := by
  rw [Fin.sum_univ_four] at he hf
  simp [index,places,Fin.sum_univ_four] at h
  have h₂ : e 2 = f 2 := by omega
  have h₁ : e 1 = f 1 := by omega
  funext i; fin_cases i <;> simp only [Fin.reduceFinMk] <;> omega

theorem sign_check {p : SP 4} (hp : Hom p 4 (2^38)) (hr : reduced p)
    (hc : signs 39 101 (value (2^40) places p) = true) : p.nonneg = true := by
  have h (a) (ha : a ∈ p.terms) : ∑ i, a.1 i = 4 := hp.degree a ha (hr.2 a ha)
  have hg : Good p (2^40) places :=
    ⟨hr,(Nat.mul_le_mul_left _ hp.size).trans_lt (by decide),
      fun a ha b hb => unique (h a ha) (h b hb)⟩
  exact hg.nonneg (k := 39) (fun a ha => bound (h a ha)) hc

def formula (c : PivotCase) (ep : EndCase) (z : HVec 4) (j : Fin 64) : ℤ :=
  let a := z 0
  let b := z 1
  let u := z 2
  let t := z 3
  let r := ep.sig*u
  let (den,p,k) := match ep.kind with
    | .zero => (b,0,-a)
    | .one => (b,b,r-a)
    | .right => (u,ep.sig*(a+b),u)
    | .left => (u,ep.sig*(a-b),-u)
    | .center => (u,ep.sig*a,0)
  let sg := fun k => cornerBit j.val k
  let h := if c = .twoMinusS then (if sg 5 < 0 then b-a else t)
           else sg 5*(if c.first then t-a else t)
  let m := if c = .twoMinusS ∧ 0 < sg 4 * ep.side then 0
           else sg 4*(if c.first then t-b else t)
  let w := if c = .twoMinusS then (if 0 < sg 1 then 0 else -t)
           else sg 1*(if c.first then t-u else t)
  let e := sg 3*(if c.first then t else t-a)
  let f := sg 2*(if c.first then t else t-b)
  let y := sg 0*(if c.first then t else t-u)
  let cost₀ := 2*t-(if c.first then b else a)
  let L := (h*f-m*e)*r+(a*f-b*e)*w+(b*h-a*m)*y
  let θ := h*den+m*k+w*p
  let slope := (f-cost₀)*den-m*k-w*p
  let ps := a*θ+b*(e*den+f*k+y*p)
  let margin := 2*t*t*t+(if c.plus then L else -L)
  let gap := 4*margin*den-2*slope*t*t
  match c with
  | .onePlusL => gap-t*ps
  | .oneMinusL => gap
  | .twoPlusS | .twoPlusL => gap-2*t*ps
  | .twoMinusL => gap-b*(t-u)*(t*den+θ)
  | .twoMinusS => if 0 < ep.side then gap+2*(t-b)*ps else gap

def coefficients (s : Simplex 4) (i : Fin 4) :=
  linear (2^40) places fun k => s k i

set_option maxHeartbeats 1200000 in
theorem reads (c : PivotCase) (ep : EndCase) (s : Simplex 4) (j : Fin 64) :
    value (2^40) places (pivotForm c ep (inputs s) j) = formula c ep (coefficients s) j := by
  rcases ep with ⟨sg,b,side⟩
  cases c <;> cases b <;>
    simp only [formula,pivotForm,coefficients,value_add,value_sub,value_mul,value_neg,
      value_byInt,value_num 0,value_num 2,value_num 4,value_input,value_ite,
      Nat.cast_ofNat,Nat.cast_zero]

