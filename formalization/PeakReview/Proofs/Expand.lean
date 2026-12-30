module

public import PeakReview.Proofs.PolynomialValue

/-! Exact binomial expansion along a single axis. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

theorem increase (x : Vec n) (e : Expn n) (j : Fin n) (k : ℕ) :
    power x (Function.update e j (e j+k)) = power x e*x j^k := by
  have he : (Function.update e j (e j+k)) =
      e+(fun i => if i=j then k else 0) := by
    ext i
    by_cases hi : i=j
    · simp [hi]
    simp [hi]
  rw [he,power_plus]
  congr 1
  rw [power,Finset.prod_eq_single j]
  · simp
  · intro i _ hi;simp [hi]
  simp

def expand (d : ℕ) (j : Fin n) (a : TermZ n) : List (TermZ n) :=
  (List.range (d-a.1 j+1)).map fun i =>
    (Function.update a.1 j (a.1 j+i),a.2*(Nat.choose (d-a.1 j) i : ℤ))

theorem expansion (x : Vec n) (a : TermZ n) (j : Fin n) (d : ℕ) :
    ((expand d j a).map (eval (power x))).sum =
    eval (power x) a*(x j+1)^(d-a.1 j) := by
  rw [expand,List.map_map,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,eval,increase,Int.cast_mul,Int.cast_natCast,one_pow]
  ring

theorem rescaled (x : Vec n) (e : Expn n) (j : Fin n) (d : ℕ) (he : e j ≤ d)
    (hp : x j+1 ≠ 0) :
    power x e*(x j+1)^(d-e j) =
    power (Function.update x j (x j/(x j+1))) e*(x j+1)^d := by
  let y := Function.update x j (x j/(x j+1))
  have hh : power x e = power y e*(x j+1)^e j := by
    rw [power,power,←Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ←Finset.mul_prod_erase _ (fun i => y i^e i) (Finset.mem_univ j)]
    have hsame : ∏ i ∈ Finset.univ.erase j, y i^e i = ∏ i ∈ Finset.univ.erase j, x i^e i := by
      refine Finset.prod_congr rfl (fun k hk => ?_)
      rw [show y k = x k from Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _]
    rw [hsame,mul_right_comm,show y j = _ from Function.update_self ..,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hp)]
  rw [hh,mul_assoc,←pow_add,Nat.add_sub_of_le he]

def deg (j : Fin n) (l : List (TermZ n)) (k : ℕ) :=
  l.foldl (fun d a => max d (a.1 j)) k

theorem degree (j : Fin n) (l : List (TermZ n)) (k : ℕ) :
    k ≤ deg j l k ∧ ∀ a ∈ l, a.1 j ≤ deg j l k := by
  induction l generalizing k with
  | nil => simp [deg]
  | cons a l ih =>
    obtain ⟨hu,ht⟩ := ih (max k (a.1 j))
    refine ⟨(le_max_left ..).trans hu,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · exact (le_max_right ..).trans hu
    exact ht _ h

theorem step (x : Vec n) (j : Fin n) (hp : x j+1 ≠ 0) (p : SP n) :
    (p.bernsteinStep j).value x =
      p.value (Function.update x j (x j/(x j+1)))*(x j+1)^deg j p.terms 0 := by
  let d := deg j p.terms 0
  let y := Function.update x j (x j/(x j+1))
  change (collectTerms (p.terms.flatMap (expand d j))).value x =
    (p.terms.map (eval (power y))).sum*(x j+1)^d
  rw [collected,sum_flat,←List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [expansion,eval,eval,mul_assoc,rescaled _ _ _ _ ((degree j _ 0).2 a ha) hp]
  exact (mul_assoc ..).symm

