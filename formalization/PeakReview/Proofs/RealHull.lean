module

public import PeakReview.Proofs.PrimitiveRay

/-! Nonnegative combinations of retained vertices and their barycentric representation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Poly

variable {x y z : HVec n} {s : Simplex n} {w p q : Vec n} {i j k : Fin n} {a b : ℝ}

open Module Submodule

variable {P Q V W : List (HVec n)} {S T : Submodule ℝ (Vec n)} {f u v : HVec n} {r t : Vec n}

inductive Hull (V : List (HVec n)) : Vec n → Prop
  | zero : Hull V 0
  | vertex {u : HVec n} : u ∈ V → Hull V (realVec u)
  | plus {x y : Vec n} : Hull V x → Hull V y → Hull V (x+y)
  | scale {a : ℝ} {x : Vec n} : 0 ≤ a → Hull V x → Hull V (a • x)

namespace Hull

theorem mono (h : Hull V p) (hl : V ⊆ W) : Hull W p := by
  induction h with
  | zero => exact zero
  | vertex h => exact vertex (hl h)
  | plus _ _ ih ih' => exact plus ih ih'
  | scale ha _ ih => exact scale ha ih

theorem span (h : Hull V p) : p ∈ space V := by
  induction h with
  | zero => exact (space V).zero_mem
  | vertex h => exact to_space h
  | plus _ _ ih ih' => exact (space V).add_mem ih ih'
  | scale ha _ ih => exact (space V).smul_mem _ ih

theorem nonpos (h : Hull V p) (hn : ∀ v ∈ V, form f (realVec v) ≤ 0) : form f p ≤ 0 := by
  induction h with
  | zero => rw [map_zero]
  | vertex h => exact hn _ h
  | plus _ _ ih ih' => rw [map_add];exact add_nonpos ih ih'
  | scale ha _ ih => rw [map_smul,smul_eq_mul];exact mul_nonpos_of_nonneg_of_nonpos ha ih

theorem between (h₁ : Hull V (p+a • r)) (h₂ : Hull V (p-b • r))
    (ha : 0 < a) (hb : 0 < b) : Hull V p := by
  have hh := (add_pos ha hb).ne'
  have h := plus (scale hb.le h₁) (scale ha.le h₂)
  rw [show b • (p+a • r)+a • (p-b • r) = (a+b) • p by module] at h
  simpa only [inv_smul_smul₀ hh] using scale (inv_pos.mpr (add_pos ha hb)).le h

theorem represented (h : Hull V p) (hs : ∀ v ∈ V, ∃ j, s j = v) : represents s p := by
  induction h with
  | zero => exact ⟨0,fun _ => le_rfl,by simp⟩
  | @vertex u hu =>
    obtain ⟨j,rfl⟩ := hs u hu
    refine ⟨fun i => if i=j then 1 else 0,fun i => by dsimp;split <;> norm_num,?_⟩
    intro i
    simp
  | plus _ _ ih ih' =>
    obtain ⟨w,hw,hx⟩ := ih
    obtain ⟨v,hv,hy⟩ := ih'
    refine ⟨w+v,fun i => add_nonneg (hw i) (hv i),?_⟩
    intro i
    simp only [Pi.add_apply,hx,hy,add_mul,Finset.sum_add_distrib]
  | @scale a x ha _ ih =>
    obtain ⟨w,hw,hx⟩ := ih
    refine ⟨a • w,fun i => mul_nonneg ha (hw i),?_⟩
    intro i
    simp only [Pi.smul_apply,smul_eq_mul,hx,Finset.mul_sum,mul_assoc]

end Hull

structure Solid (i : Fin n) (P V : List (HVec n)) : Prop where
  compact : bounded P i
  nodup : V.Nodup
  positive : ∀ v ∈ V, 0 < v i
  primitive : ∀ v ∈ V, normalized v
  admissible : ∀ v ∈ V, feasible P (realVec v)
  extreme : ∀ p, feasible P p → 0 < p i → finrank ℝ (tight P p) = 1 →
    ∃ v ∈ V, ∃ a : ℝ, 0 < a ∧ a • realVec v = p

