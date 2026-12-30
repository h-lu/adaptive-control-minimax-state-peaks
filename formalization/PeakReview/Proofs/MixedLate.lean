module

public import PeakReview.Proofs.MixedQuickPass

/-! A necessary condition for an undecided mixed cell. The radius is sampled at the first capped support and its lower estimate is used in both acceptance tests. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


/-- Variables after both contractions, the projection samples and the cap on V. -/
structure Data where
  a : Band
  b : Band
  g : Band
  r : Band

def Data.ok (m : Data) : Prop := m.a.h ≤ scale ∧ m.b.h ≤ scale ∧ m.b.l ≤ scale ∧ m.g.h ≤ scale

def Raw (m : Data) (d : ℕ) (f : BoundsI) (G H : ℤ) : Prop :=
  let R := min G f.r
  let q := max (mScale/2) (m.r.l:ℤ)
  let q := if d = 1 then max q (2*mScale*mScale/(R-2*mScale)) else q
  let F := min (min (R-m.r.l) H) f.half
  let F := if d = 1 then F else min F f.bias
  (d ≠ 1 ∨ 14*mScale ≤ 3*R) ∧ 0 ≤ f.pairSum ∧
    mixPass m.a.val m.b.val F (min G f.s) m.r.l q m.g.val = false

def approx (d : ℕ) (k R r : ℕ) : ℕ :=
  let q := big 500000 r
  bif Nat.beq d 1 then big q (2000000000000 /ₙ (R -ₙ (k +ₙ 2000000))) else q

def finish (m : Data) (d : ℕ) (k : ℕ) (w : Gains) (G H : ℕ) : Bool :=
  let R := small (k +ₙ G) w.r
  let q := approx d k R m.r.l
  let f := small (small (k +ₙ R -ₙ m.r.l) (2 *ₙ k +ₙ H)) (k +ₙ w.half)
  let F := bif Nat.beq d 1 then f else small f w.bias
  (Nat.beq d 1 && Nat.blt (3 *ₙ R) (14000000 +ₙ 3 *ₙ k)) ||
    Nat.blt w.pair (2 *ₙ k) ||
    check m.a m.b m.g k m.r.l q F (small (k +ₙ G) w.s)

theorem approx_le {d k R r : ℕ} {X : ℤ}
    (hr : X+k ≤ R) (hn : d ≠ 1 ∨ 14*mScale ≤ 3*X) :
    (approx d k R r : ℤ) ≤
    let q := max (mScale/2) (r:ℤ)
    if d = 1 then max q (2*mScale*mScale/(X-2*mScale)) else q := by
  simp only [approx,Bool.cond_eq_ite,Nat.beq_eq,big_nat]
  have e : (↑(500000:ℕ):ℤ) = mScale/2 := by decide
  rw [apply_ite (Nat.cast : ℕ → ℤ)]
  simp only [Nat.cast_max,e]
  split
  next hd =>
    apply max_le_max le_rfl
    have hx := hn.resolve_left (not_not.mpr hd)
    have hm : mScale = 1000000 := rfl
    have hd' : 0 < X-2*mScale := by omega
    rw [cast_div,cast_sub,Nat.add_eq,Int.natCast_add]
    have hle : X-2*mScale ≤ max 0 ((R:ℤ) - (k+↑(2000000:ℕ))) := by omega
    have hl : 0 < max 0 ((R:ℤ) - (k+↑(2000000:ℕ))) := hd'.trans_le hle
    have hh := Check.floor_bounds (↑(2000000000000:ℕ)) (max 0 ((R:ℤ) - (k+↑(2000000:ℕ)))) hl
    apply (Int.le_ediv_iff_mul_le hd').mpr
    exact le_trans (mul_le_mul_of_nonneg_left hle (Int.ediv_nonneg (by positivity) hl.le))
      (hh.1.trans_eq (by decide))
  exact le_rfl


theorem finish_no {d k G H : ℕ} {m : Data} {f : BoundsI} {w : Gains}
    (he : Enough k w f) (hok : m.ok) (h : Raw m d f G H) :
    finish m d k w G H = false := by
  obtain ⟨ha,hb,hl,hg⟩ := hok
  obtain ⟨hn,hp,hf⟩ := h
  have hr : min (G:ℤ) f.r + k ≤ ↑(small (k +ₙ G) w.r) := by
    rw [small_nat,Nat.cast_min,Nat.add_eq,Int.natCast_add]; have := he.r; omega
  apply Bool.eq_false_iff.mpr
  intro ht
  simp only [finish,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at ht
  rcases ht with ((⟨hd,ht⟩|ht)|ht)
  · simp only [Nat.mul_eq,Nat.add_eq] at ht hr
    have hm : mScale = 1000000 := rfl
    have := hn.resolve_left (not_not.mpr hd)
    omega
  · have := he.pair
    rw [Nat.mul_eq] at ht
    omega
  have hq := approx_le (r := m.r.l) hr hn
  apply Bool.false_ne_true
  rw [← hf]
  apply check_works ha hb hl hg hq _ _ ht
  · have hh := he.half
    have hw := he.bias
    simp only [Bool.cond_eq_ite,Nat.beq_eq]
    rw [apply_ite (Nat.cast : ℕ → ℤ)]
    simp only [small_nat,cast_sub,Nat.add_eq,Nat.mul_eq,Nat.cast_min,Int.natCast_mul,
      Int.natCast_add,Nat.cast_ofNat] at hr ⊢
    split <;> omega
  have := he.s
  rw [small_nat,Nat.cast_min,Nat.add_eq,Int.natCast_add]; omega

