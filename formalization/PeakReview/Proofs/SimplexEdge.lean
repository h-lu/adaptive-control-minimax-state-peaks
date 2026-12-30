module

public import PeakReview.Proofs.EdgeWeights

/-! An exact closed cover by the two simplices obtained by edge bisection. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Poly

variable {x y z : HVec n} {s : Simplex n} {w p q : Vec n} {i j k : Fin n} {a b : ℝ}

theorem update_pos {s : Simplex (n+1)} (hs : positiveLast s) {x : HVec (n+1)}
    (hx : 0 < x (Fin.last n)) (i) : positiveLast (Function.update s i x) := by
  intro k
  by_cases he : k=i
  · rwa [he,Function.update_self]
  rw [Function.update_of_ne he]
  exact hs k

theorem split_rep (h : i ≠ j) (ha : 0 < a) (hb : 0 < b)
    (hx : realVec x = a • realVec (s i) + b • realVec (s j)) (p : Vec n) :
    represents s p ↔ represents (Function.update s i x) p ∨ represents (Function.update s j x) p := by
  have hy := hx.trans (add_comm _ _)
  constructor
  · rintro ⟨w,hw,hp⟩
    rcases le_total (w i*b) (w j*a) with h₁|h₂
    · exact .inl (replace h ha hx hw hp h₁)
    exact .inr (replace h.symm hb hy hw hp h₂)
  exact Or.rec (restore h ha hb hx) (restore h.symm hb ha hy)

theorem simplexSplit : Claim.simplexSplit := by
  intro d s hs i j hij
  let l := Fin.last d
  let y := hscale (s j l) (s i) + hscale (s i l) (s j)
  have hy : 0 < y l := add_pos (mul_pos (hs j) (hs i)) (mul_pos (hs i) (hs j))
  have hx := primitive_pos hy
  obtain ⟨c,hc,he⟩ := primitive y
  have hm : realVec (primH y) =
      (c⁻¹*(s j l:ℝ)) • realVec (s i) + (c⁻¹*(s i l:ℝ)) • realVec (s j) := by
    conv => lhs;rw [←inv_smul_smul₀ hc.ne' (realVec (primH y)),←he]
    rw [show realVec y = _ from plus _ _,scaled,scaled,smul_add,smul_smul,smul_smul]
  exact ⟨update_pos hs hx i,update_pos hs hx j,
    split_rep hij (mul_pos (inv_pos.mpr hc) (Int.cast_pos.mpr (hs j)))
      (mul_pos (inv_pos.mpr hc) (Int.cast_pos.mpr (hs i))) hm⟩

