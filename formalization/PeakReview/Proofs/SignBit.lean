module

public import PeakReview.Proofs.Encode

/-! At a negative coefficient the top bit of the corresponding digit must be set. -/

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

def flags (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => 2^k + 2^(k+1)*flags k t

theorem flags_digit (k i t : ℕ) (hi : i < t) :
    (flags k t / (2^(k+1))^i) % (2^(k+1)) = 2^k := by
  have h : (2:ℕ)^k < 2^(k+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  induction i generalizing t with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      rw [pow_zero,Nat.div_one,flags,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,flags,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt h,zero_add]
      exact ih t (by omega)

theorem high_bit {v k i : ℕ}
    (h : 2^k ≤ (v / (2^(k+1))^i) % (2^(k+1))) :
    v.testBit (k+(k+1)*i) = true := by
  let z := (v / (2^(k+1))^i) % (2^(k+1))
  have hh : z / 2^k = 1 := by
    apply Nat.div_eq_of_lt_le
    · rwa [one_mul]
    have he : z < 2^(k+1) := Nat.mod_lt _ (by positivity)
    simpa only [pow_succ',one_add_one_eq_two] using he
  have ht : z.testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq,hh]
    rfl
  unfold z at ht
  rw [Nat.testBit_mod_two_pow,←pow_mul,Nat.testBit_div_two_pow] at ht
  exact (Bool.and_eq_true .. |>.mp ht).2

theorem negative_digit {i : ℕ} {z u v c : ℤ}
    (hc : c < 0) (hm : 2*c.natAbs < B) (hu : 2*u.natAbs < B^i)
    (hz : z = u + (B:ℤ)^i * (c+(B:ℤ)*v)) (hp : 0 ≤ z) :
    B/2 ≤ z.toNat / B^i % B := by
  have hpos : 0 < B := by omega
  have hb : 0 < (B:ℤ)^i := by positivity
  have hl : 2*u.natAbs < (B:ℤ)^i := by exact_mod_cast hu
  have he : u / (B:ℤ)^i = 0 ∨ u / (B:ℤ)^i = -1 := by
    by_cases hn : u < 0
    · right
      rw [Int.ediv_eq_iff_of_pos hb,neg_one_mul]
      omega
    left
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hx : 0 ≤ u / (B:ℤ)^i + c + B ∧ u / (B:ℤ)^i + c + B < B ∧
      (↑(B/2):ℤ) ≤ u / (B:ℤ)^i + c + B := by omega
  have hh : ((z.toNat / B^i % B : ℕ):ℤ) = u / (B:ℤ)^i + c + B := by
    rw [Int.natCast_emod,Int.natCast_ediv,Int.toNat_of_nonneg hp,Nat.cast_pow,hz,
      Int.add_mul_ediv_left _ _ hb.ne',←add_assoc,Int.add_mul_emod_self_left]
    calc
      _ = (u / (B:ℤ)^i + c + B) % B := by
        simpa only [mul_one] using (Int.add_mul_emod_self_left (u / (B:ℤ)^i+c) B 1).symm
      _ = _ := Int.emod_eq_of_lt hx.1 hx.2.1
  exact Int.ofNat_le.mp (hh.symm ▸ hx.2.2)

def signs (k t : ℕ) (z : ℤ) : Bool :=
  decide (0 ≤ z) && (z.toNat &&& flags k t == 0)

theorem Good.nonneg {t : ℕ} (h : Good p (2^(k+1)) w)
    (hl : ∀ a ∈ p.terms, index w a.1 < t)
    (hs : signs k t (code (2^(k+1)) w p.terms) = true) : p.nonneg = true := by
  simp only [signs,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  apply List.all_eq_true.mpr
  intro a ha
  apply decide_eq_true
  by_contra! hn
  obtain ⟨u,v,he,hu,hm⟩ := h.extract ha
  have hz := negative_digit hn hm hu he hs.1
  rw [show (2:ℕ)^(k+1)/2 = 2^k by rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]] at hz
  have hz' := high_bit (k := k) (i := index w a.1) hz
  have hf := high_bit (k := k) (i := index w a.1) (flags_digit k _ _ (hl _ ha)).ge
  have he' := congrArg (fun v : ℕ => v.testBit (k+(k+1)*index w a.1)) hs.2
  simp only [Nat.testBit_and,hz',hf,Nat.zero_testBit] at he'
  contradiction

