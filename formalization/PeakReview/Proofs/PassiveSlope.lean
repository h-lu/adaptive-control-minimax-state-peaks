module

public import PeakReview.Proofs.SteepResponse

/-! The sharp scalar estimate after signing the axes and taking the opposite endpoint. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Passive

variable {a b h m e f A B C F J X Y Z U W R M L T : ℝ}

open Reflect

variable {z p u d q v : Point} {μ ν : ℝ}

theorem slope (ha : 0 ≤ a) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hh : h ≤ 1-a/2) (hml : -1+b/2 ≤ m) (hm : m ≤ 1-b/2) (he : e ≤ 1) (hf : f ≤ 1)
    (hs : 0 ≤ a*X+b*Y)
    (hc : |(b*e-a*f)*X - (b*h-a*m)*Y| ≤ 3)
    (hl : |(b*e-a*f)*X| ≤ 3)
    (hr : ∀ A F B, a = A*b → Reduced b A h m e f F B → B*X ≤ 3) :
    a*(h*X+m*Y)+b*(e*X+f*Y) ≤ 3+(2-b+a/2)*(a*X+b*Y) := by
  let c := 2-b+a/2
  change _ ≤ 3+c*(a*X+b*Y)
  rcases le_or_gt (h+f) c with ht|ht
  · linarith [mul_le_mul_of_nonneg_right ht hs,(abs_le.mp hc).2]
  have hab : a < b := by unfold c at ht;linarith
  have hp := ha.trans_lt hab
  rcases le_or_gt X 0 with hx|hx
  · have hy : 0 ≤ Y := by
      apply nonneg_of_mul_nonneg_right _ hp
      linarith [mul_nonpos_of_nonneg_of_nonpos ha hx]
    have hk : 0 ≤ b*h-a*m - b*(h+f-c) := by
      unfold c
      linarith [mul_le_mul_of_nonneg_left hm ha,mul_le_of_le_one_right hb hf,
        mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hb₁)]
    linarith [(abs_le.mp hl).2,mul_nonneg hk hy,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha (sub_nonneg.mpr ht.le)) hx]
  let A := a/b
  have ha' : a=A*b := (div_mul_cancel₀ _ hp.ne').symm
  have s : Steep b A h m e f := by
    refine ⟨hp,hb₁,div_nonneg ha hp.le,(div_lt_one hp).mpr hab,by rwa [←ha'],
      hml,hm,he,hf,?_⟩
    rw [←ha'];exact ht
  let F := f+A*m
  let B := b*(e+A*h-A*F)
  have hB : B*X ≤ 3 := by
    rcases le_or_gt B 0 with h|h
    · linarith [mul_nonpos_of_nonpos_of_nonneg h hx.le]
    exact hr A F B ha' ⟨s,rfl,rfl,h⟩
  have heq : a*(h*X+m*Y)+b*(e*X+f*Y) = B*X+F*(a*X+b*Y) := by
    unfold B F
    rw [ha']
    ring
  rw [heq]
  exact add_le_add hB (mul_le_mul_of_nonneg_right (show F ≤ c by unfold c;rw [ha'];exact s.Fhigh) hs)

theorem sharp (hi : Reflect.Trial p d u z X μ) (hj : Second q v z Y ν)
    (hu : |2*μ-u ⬝ᵥ z| ≤ width z) (ha : 0 ≤ d 0) (hb : 0 ≤ d 1)
    (hs : 0 ≤ d 0*X+d 1*Y) :
    d 0*(half p u 0*X+half p u 1*Y) + d 1*(half q v 0*X+half q v 1*Y) ≤
      3+(2-d 1+d 0/2)*(d 0*X+d 1*Y) := by
  have hh := (row_bounds hi 0).2.1
  have hm := (row_bounds hi 1).2.1
  have hd := (row_bounds hi 1).1
  rw [abs_of_nonneg ha] at hh
  rw [abs_of_nonneg hb] at hd hm
  have he (p u : Point) :
      d 1*half p u 0 - d 0*half p u 1 = Reflect.det p u d := by
    rw [←cross_half,cross];ring
  refine slope ha hb (by linarith [abs_nonneg (p 1)]) (abs_le.mp hh).2
    (by linarith [(abs_le.mp hm).1]) (abs_le.mp hm).2
    (abs_le.mp ((other_bounds hj).1 0)).2 (abs_le.mp ((other_bounds hj).1 1)).2 ?_ ?_ ?_ ?_
  · exact hs
  · rw [he,he];exact Reflect.first hi hj
  · rw [he];exact only_first hi hj
  exact fun _ _ _ ha' s => steep_response hi hj hu ha' s

