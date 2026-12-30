module

public import PeakReview.Proofs.Powers

/-! Integer evaluation at powers of one base. A selected term separates the lower and higher powers. -/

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

def index (w e : Expn n) := ∑ j, w j * e j
def point (B : ℕ) (w : Expn n) : Vec n := fun j => (B:ℝ)^w j
def unitTerm (B : ℕ) (w : Expn n) (a : TermZ n) : ℤ := a.2 * (B:ℤ)^index w a.1
def code (B : ℕ) (w : Expn n) (l : List (TermZ n)) : ℤ := (l.map (unitTerm B w)).sum

theorem cast_code (B : ℕ) (w : Expn n) (p : SP n) :
    (code B w p.terms : ℝ) = p.value (point B w) := by
  rw [code,SP.value,Int.cast_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,unitTerm,Int.cast_mul,Int.cast_pow,Int.cast_natCast,point,
    ←pow_mul,Finset.prod_pow_eq_pow_sum,index]

variable {B : ℕ} {w : Expn n} {l : List (TermZ n)} {k : ℕ}

theorem code_nil (B : ℕ) (w : Expn n) : code B w [] = 0 := rfl

theorem code_cons (B : ℕ) (w : Expn n) (a : TermZ n) (l : List (TermZ n)) :
    code B w (a :: l) = a.2 * (B:ℤ)^index w a.1 + code B w l := by
  rw [code,List.map_cons,List.sum_cons]; rfl

theorem mass_cons (a : TermZ n) (l : List (TermZ n)) :
    mass (a :: l) = a.2.natAbs + mass l := by
  rw [mass,List.map_cons,List.sum_cons]; rfl

theorem unit_le (hB : 0 < B) (ha : index w a.1 < k) :
    (unitTerm B w a).natAbs * B ≤ a.2.natAbs * B^k := by
  rw [unitTerm,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,mul_assoc,←pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB ha)

theorem code_le (hB : 0 < B) (h : ∀ a ∈ l, index w a.1 < k) :
    (code B w l).natAbs * B ≤ mass l * B^k := by
  induction l with
  | nil => simp [code,mass]
  | cons a t ih =>
    rw [code_cons,mass_cons,add_mul]
    refine (Nat.mul_le_mul_right B (Int.natAbs_add_le ..)).trans ?_
    rw [add_mul]
    exact Nat.add_le_add (unit_le hB (h _ (by simp)))
      (ih fun b hb => h _ (List.mem_cons_of_mem _ hb))

theorem separated (hB : 0 < B) (h : ∀ a ∈ l, index w a.1 ≠ k) :
    ∃ u v : ℤ, code B w l = u + (B:ℤ)^(k+1)*v ∧ u.natAbs*B ≤ mass l * B^k := by
  induction l with
  | nil => exact ⟨0,0,by simp [code],by simp⟩
  | cons a t ih =>
    obtain ⟨u,v,he,hl⟩ := ih fun b hb => h _ (List.mem_cons_of_mem _ hb)
    rw [code_cons,he,mass_cons,add_mul]
    rcases (h a (by simp)).lt_or_gt with ha|ha
    · refine ⟨unitTerm B w a + u,v,by rw [←add_assoc];rfl,?_⟩
      refine (Nat.mul_le_mul_right B (Int.natAbs_add_le ..)).trans ?_
      rw [add_mul]
      exact Nat.add_le_add (unit_le hB ha) hl
    refine ⟨u,a.2 * (B:ℤ)^(index w a.1-(k+1))+v,?_,by omega⟩
    have hh : (B:ℤ)^(k+1)*(B:ℤ)^(index w a.1-(k+1)) = (B:ℤ)^index w a.1 := by
      rw [←pow_add,Nat.add_sub_of_le ha]
    linear_combination -a.2*hh

theorem small_lower {u : ℤ} {m : ℕ} (hm : 2*m < B) (hu : u.natAbs * B ≤ m * B^k) :
    2*u.natAbs < B^k := by
  have hb : 0 < B := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := B)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 2 hu).trans_lt (by
    rw [←mul_assoc,mul_comm (B^k)]
    exact Nat.mul_lt_mul_of_pos_right hm (by positivity))

structure Good (p : SP n) (B : ℕ) (w : Expn n) : Prop where
  normal : reduced p
  small : 2 * mass p.terms < B
  inj : ∀ a ∈ p.terms, ∀ b ∈ p.terms, index w a.1 = index w b.1 → a.1 = b.1

theorem Good.positive (h : Good p B w) : 0 < B :=
  lt_of_le_of_lt (Nat.zero_le _) h.small

theorem Good.extract (h : Good p B w) (ha : a ∈ p.terms) :
    ∃ u v : ℤ, code B w p.terms =
      u + (B:ℤ)^index w a.1 * (a.2+(B:ℤ)*v) ∧
      2*u.natAbs < B^index w a.1 ∧ 2*a.2.natAbs < B := by
  let t := p.terms.erase a
  have ht : p.terms.Perm (a :: t) := List.perm_cons_erase ha
  have hd := (List.nodup_cons.mp (show (a.1 :: t.map Prod.fst).Nodup from
    ((ht.map Prod.fst).nodup_iff).mp h.normal.1)).1
  have hi : ∀ b ∈ t, index w b.1 ≠ index w a.1 := by
    intro b hb he
    exact hd (List.mem_map.mpr ⟨b,hb,h.inj b (List.mem_of_mem_erase hb) _ ha he⟩)
  obtain ⟨u,v,he,hu⟩ := separated h.positive hi
  have hc : code B w p.terms = code B w (a :: t) := (ht.map _).sum_eq
  have hm : mass p.terms = mass (a :: t) := (ht.map _).sum_eq
  rw [mass_cons] at hm
  have hm' := h.small
  refine ⟨u,v,?_,small_lower (by omega) hu,by omega⟩
  rw [hc,code_cons,he,pow_succ]
  ring

