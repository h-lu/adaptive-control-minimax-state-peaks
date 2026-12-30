module

public import PeakReview.Proofs.Encode

/-! The size of the encoded evaluation detects the highest occupied power exactly. -/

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

theorem Good.lower (h : Good p B w) (ha : a ∈ p.terms) :
    B^index w a.1 ≤ 2*(code B w p.terms).natAbs := by
  obtain ⟨u,v,he,hu,hs⟩ := h.extract ha
  have hn : a.2+(B:ℤ)*v ≠ 0 := by
    intro hz
    have hm : B * v.natAbs = a.2.natAbs := by
      have ht : (B:ℤ)*v = -a.2 := by omega
      simpa only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] using
        congrArg Int.natAbs ht
    have hp := h.normal.2 _ ha
    by_cases hv : v = 0
    · simp [hv] at hz
      contradiction
    have ht := Nat.mul_le_mul_left B (show 1 ≤ v.natAbs from Int.natAbs_pos.mpr hv)
    rw [mul_one] at ht
    omega
  have ht : B^index w a.1 ≤ (code B w p.terms - u).natAbs := by
    rw [he,add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn)
  have he' := ht.trans (Int.natAbs_sub_le ..)
  omega

theorem Good.cut (h : Good p B w) (k : ℕ) :
    2*(code B w p.terms).natAbs < B^k ↔ ∀ a ∈ p.terms, index w a.1 < k := by
  constructor
  · intro hk a ha
    by_contra! hn
    exact (hk.not_ge ((Nat.pow_le_pow_right h.positive hn).trans (h.lower ha)))
  exact fun hk => small_lower h.small (code_le h.positive hk)

def detected (bits stride : ℕ) (v : ℤ) := (2*v.natAbs).log2 / (bits*stride)

theorem Good.determine {bits stride : ℕ} (hb : 0 < bits) (hs : 0 < stride)
    (h : Good p (2^bits) w) (j : Fin n)
    (hd : ∀ a ∈ p.terms, a.1 j * stride ≤ index w a.1 ∧
      index w a.1 < (a.1 j+1)*stride) :
    detected bits stride (code (2^bits) w p.terms) = deg j p.terms 0 := by
  have hh (k : ℕ) :
      detected bits stride (code (2^bits) w p.terms) ≤ k ↔ deg j p.terms 0 ≤ k := by
    rw [detected,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by positivity)]
    let z := 2*(code (2^bits) w p.terms).natAbs
    have he : z.log2 < (k+1)*(bits*stride) ↔ z < 2^((k+1)*(bits*stride)) := by
      by_cases hz : z = 0
      · rw [hz,show Nat.log2 0 = 0 from rfl]
        exact iff_of_true (by positivity) (by positivity)
      exact Nat.log2_lt hz
    rw [he,show (k+1)*(bits*stride) = bits*((k+1)*stride) by ring,pow_mul]
    unfold z
    rw [h.cut]
    constructor
    · intro hh
      refine deg_le (by omega) fun a ha => ?_
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right ((hd _ ha).1.trans_lt (hh _ ha)))
    intro hk a ha
    have ht := ((degree j _ 0).2 a ha).trans hk
    exact (hd _ ha).2.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))
  exact le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)

