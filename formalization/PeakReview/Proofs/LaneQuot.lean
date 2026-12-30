module

public import PeakReview.Proofs.LaneFlag

/-! Long division on all fields with the full integer remainder preserved. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp

variable {x y z a b k j : ℕ} {f g h : ℕ → ℕ}


def quot (n x : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,_ => (0,x)
  | k+1,y =>
    let ⟨q,r⟩ := quot n x k (y +ₗ y)
    let e := geq n r y
    ((q +ₗ q) +ₗ e, r -ₗ gate y e)

theorem rem_base (a b : ℕ) (hb : 0 < b) :
    let r := a%(b+b)
    let d := a/(b+b)
    let e := decide (b ≤ r)
    d+d+e.toNat = a/b ∧ (bif e then b else 0) ≤ r ∧ r - (bif e then b else 0) = a%b := by
  dsimp only
  have hr := Nat.mod_lt a (show 0 < b+b by omega)
  have he := Nat.div_add_mod (a) (b+b)
  rw [add_mul] at he
  by_cases h : b ≤ a%(b+b)
  · simp only [decide_eq_true h,Bool.cond_true,Bool.toNat_true]
    have hq : a/b = a/(b+b)+a/(b+b)+1 := by
      apply Nat.div_eq_of_lt_le <;> rw [mul_comm _ b] <;> simp only [mul_add,mul_one] <;> omega
    rw [Nat.mod_eq_sub_mul_div (x := a) (k := b),hq]
    simp only [mul_add,mul_one];exact ⟨trivial,by omega,by omega⟩
  simp only [decide_eq_false h,Bool.cond_false,Bool.toNat_false,add_zero,tsub_zero]
  have hq : a/b = a/(b+b)+a/(b+b) := by
    apply Nat.div_eq_of_lt_le <;> rw [mul_comm _ b] <;> simp only [mul_add,mul_one] <;> omega
  rw [Nat.mod_eq_sub_mul_div (x := a) (k := b),hq]
  simp only [mul_add];exact ⟨trivial,by omega,by omega⟩

theorem Data.divide (hx : Data n x f) (hy : Data n y g)
    (he : ∀ j, j < n → f j < g j * 2^k ∧ g j * 2^k ≤ T) :
    Data n (quot n x k y).1 (fun j => f j / g j) ∧
    Data n (quot n x k y).2 (fun j => f j % g j) := by
  induction k generalizing g y with
  | zero =>
    simp only [pow_zero,mul_one] at he
    exact ⟨(zero n).change fun j hj => (Nat.div_eq_of_lt (he j hj).1).symm,
      hx.change fun j hj => (Nat.mod_eq_of_lt (he j hj).1).symm⟩
  | succ k ih =>
    have h₀ : ∀ j, j < n → 0 < g j := by
      intro i hi
      apply Nat.pos_of_ne_zero
      intro hz
      have hh := (he i hi).1;rw [hz,zero_mul] at hh;omega
    have h₁ : ∀ j, j < n → f j < (g j + g j)*2^k ∧ (g j + g j)*2^k ≤ T := by
      intro i hi
      rw [show (g i+g i)*2^k = g i*2^(k+1) by rw [pow_succ];ring]
      exact he i hi
    have h₂ : ∀ j, j < n → g j + g j ≤ T := fun i hi =>
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (h₁ i hi).2
    obtain ⟨hQ,hR⟩ := ih
      (hy.add hy fun i hi => (h₂ i hi).trans_lt (by decide : T < B)) h₁
    have h₃ : ∀ j, j < n → g j < T := fun i hi => by
      have := h₀ i hi;have := h₂ i hi;omega
    have hr := hR.geq_val hy (fun i hi => (Nat.mod_lt _ (by have := h₀ i hi;omega)).trans_le
      (h₂ i hi)) h₃
    have hw := hr.gate hy
    have hd := hR.sub hw (fun i hi => (rem_base (f i) (g i) (h₀ i hi)).2.1)
    have hl : ∀ j, j < n → f j / g j < B := fun i hi =>
      (Nat.div_le_self ..).trans_lt (hx.fits i hi)
    have hg := hQ.add hQ (fun i hi => by
      have := (rem_base (f i) (g i) (h₀ i hi)).1
      have := hl i hi;omega)
    have ha := hg.add hr (fun i hi => (rem_base (f i) (g i) (h₀ i hi)).1.trans_lt (hl i hi))
    exact ⟨ha.change (fun i hi => (rem_base (f i) (g i) (h₀ i hi)).1),
      hd.change (fun i hi => (rem_base (f i) (g i) (h₀ i hi)).2.2)⟩

