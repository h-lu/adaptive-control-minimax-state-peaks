module

public import PeakReview.Proofs.Generate

/-! The enumeration in startCube lists every Boolean vertex exactly once. -/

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

namespace UnitCube

variable {d : ℕ} {p q : Vec (d+1)} {u : HVec (d+1)} {j : Fin d}

def bits (d k : ℕ) (j : Fin d) := k.testBit (d-1-j.val)

theorem complete (d : ℕ) : Function.Bijective (fun k : Fin (2^d) => bits d k.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  intro k l h
  apply Fin.ext
  refine Nat.eq_of_testBit_eq (fun i => ?_)
  rcases lt_or_ge i d with hi|hi
  · have hh := congrFun h (⟨d-1-i,by omega⟩ : Fin d)
    simp only [bits,show d-1-(d-1-i)=i by omega] at hh
    exact hh
  have hl : 2^d ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) hi
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le k.isLt hl),
    Nat.testBit_lt_two_pow (lt_of_lt_of_le l.isLt hl)]

def vertex (d k : ℕ) (i : Fin (d+1)) : ℤ :=
  if i.val = d ∨ k.testBit (d-1-i.val) then 1 else 0

theorem denominator {k} : vertex d k (Fin.last d) = 1 := by simp [vertex]
theorem value_at {k} : vertex d k j.castSucc = if bits d k j then 1 else 0 := by
  simp [vertex,j.isLt.ne,bits];rfl

theorem mem : u ∈ (startCube d).verts ↔ ∃ k < 2^d, vertex d k = u := by
  simp [startCube];rfl

theorem nodup (d : ℕ) : (startCube d).verts.Nodup := by
  change ((List.range (2^d)).map (vertex d)).Nodup
  refine List.nodup_range.map_on ?_
  intro k hk l hl he
  have he' : (⟨k,List.mem_range.mp hk⟩ : Fin (2^d)) = ⟨l,List.mem_range.mp hl⟩ := by
    apply (complete d).1
    ext i
    have hh := congrFun he i.castSucc
    rw [value_at,value_at] at hh
    change bits d k i = bits d l i
    revert hh;cases bits d k i <;> cases bits d l i <;> norm_num
  exact congrArg Fin.val he'

theorem realize (hp : 0 < p (Fin.last d))
    (h : ∀ j : Fin d, p j.castSucc = 0 ∨ p j.castSucc = p (Fin.last d)) :
    ∃ u ∈ (startCube d).verts, ∃ a : ℝ, 0 < a ∧ a • realVec u = p := by
  obtain ⟨k,hk⟩ := (complete d).2 (fun j => decide (p j.castSucc = p (Fin.last d)))
  refine ⟨vertex d k.val,mem.mpr ⟨_,k.isLt,rfl⟩,_,hp,?_⟩
  ext i
  induction i using Fin.lastCases with
  | last => simp [denominator]
  | cast j =>
    have he : bits d k.val j = decide (p j.castSucc = p (Fin.last d)) := congrFun hk j
    rw [Pi.smul_apply,smul_eq_mul,realVec_at,value_at,he]
    rcases h j with h₁|h₁
    · simp [h₁,hp.ne]
    simp [h₁]

