module

public import PeakReview.Proofs.MixedGains

/-! The mixed tests are monotone in their upper support bounds and lower reciprocal radius. A negative axial coefficient is harmless for either endpoint of a. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def scale : ℕ := 1000000
theorem scale_eq : mScale = (scale:ℤ) := rfl
theorem scale_pos : 0 < scale := by decide

def mainTest (a b : Band) (k r q F G : ℕ) : Bool :=
  Nat.ble (a.h *ₙ F +ₙ b.h *ₙ G)
    (2 *ₙ scale *ₙ scale +ₙ q *ₙ (2 *ₙ scale -ₙ (a.h +ₙ b.h)) +ₙ
      a.h *ₙ (2 *ₙ k +ₙ r) +ₙ b.h *ₙ k)

def spare (b g : Band) :=
  up (2 *ₙ (scale -ₙ b.l) *ₙ (b.l +ₙ g.h)) b.l

def axialTest (a b g : Band) (k q F : ℕ) : Bool :=
  !(Nat.beq b.l 0) && Nat.ble (a.h *ₙ (F +ₙ spare b g))
    ((scale -ₙ b.h) *ₙ (q +ₙ 2 *ₙ (scale -ₙ g.h)) +ₙ a.h *ₙ (2 *ₙ k +ₙ 2 *ₙ g.l))

def check (a b g : Band) (k r q F G : ℕ) :=
  mainTest a b k r q F G || axialTest a b g k q F

variable {a b g : Band} {k r q F G : ℕ} {Q f t : ℤ}

theorem main_works (ha : a.h ≤ scale) (hb : b.h ≤ scale)
    (hQ : (q:ℤ) ≤ Q) (hf : f+2*(k:ℤ) ≤ F) (ht : t+(k:ℤ) ≤ G)
    (h : mainTest a b k r q F G) :
    a.val.hi*(f-r)+b.val.hi*t ≤
      2*mScale*mScale+Q*(2*mScale-a.val.hi-b.val.hi) := by
  simp only [mainTest,Nat.ble_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at h
  have hh : a.h+b.h ≤ 2*scale := by omega
  have he := Int.ofNat_le.mpr h
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_sub hh,Nat.cast_ofNat] at he
  simp only [Band.val,scale_eq]
  linarith only [he,mul_le_mul_of_nonneg_left hf (Int.natCast_nonneg a.h),
    mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg b.h),
    mul_le_mul_of_nonneg_right hQ (by omega : 0 ≤ 2*(scale:ℤ)-a.h-b.h)]

theorem spare_val (hl : b.l ≤ scale) :
    (spare b g : ℤ) = roundUp (2*(mScale-b.val.lo)*(b.val.lo+g.val.hi)) b.val.lo := by
  simp only [spare,up_val,Band.val,Nat.sub_eq,Nat.mul_eq,Nat.add_eq,Int.natCast_mul,
    Int.natCast_add,Int.natCast_sub hl,Nat.cast_ofNat,scale_eq]

theorem axial_works (hb : b.h ≤ scale) (hl : b.l ≤ scale) (hg : g.h ≤ scale)
    (hQ : (q:ℤ) ≤ Q) (hf : f+2*(k:ℤ) ≤ F) (h : axialTest a b g k q F) :
    0 < b.val.lo ∧
    let c := f-2*g.val.lo+roundUp (2*(mScale-b.val.lo)*(b.val.lo+g.val.hi)) b.val.lo
    c*(if 0 ≤ c then a.val.hi else a.val.lo) ≤
      (mScale-b.val.hi)*(Q+2*(mScale-g.val.hi)) := by
  simp only [axialTest,Bool.and_eq_true,Nat.ble_eq,Nat.sub_eq,Nat.add_eq,Nat.mul_eq] at h
  obtain ⟨hn,h⟩ := h
  constructor
  · by_contra hv
    have hz : b.l = 0 := by dsimp only [Band.val] at hv; omega
    simp [hz] at hn
  have he := Int.ofNat_le.mpr h
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_sub hb,Int.natCast_sub hg,
    Nat.cast_ofNat] at he
  rw [← spare_val hl]
  dsimp only [Band.val,scale_eq]
  have hb' : 0 ≤ (scale:ℤ)-b.h := by omega
  split
  · linarith only [he,mul_le_mul_of_nonneg_left hf (Int.natCast_nonneg a.h),
      mul_le_mul_of_nonneg_left hQ hb']
  next hc =>
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (Int.natCast_nonneg _))
      (mul_nonneg hb' (by omega))

theorem check_works (ha : a.h ≤ scale) (hb : b.h ≤ scale) (hl : b.l ≤ scale) (hg : g.h ≤ scale)
    (hQ : (q:ℤ) ≤ Q) (hf : f+2*(k:ℤ) ≤ F) (ht : t+(k:ℤ) ≤ G)
    (h : check a b g k r q F G) : mixPass a.val b.val f t r Q g.val := by
  rw [check,Bool.or_eq_true] at h
  dsimp only [mixPass]
  rw [Bool.or_eq_true]
  rcases h with h|h
  · exact .inl (decide_eq_true (main_works ha hb hQ hf ht h))
  obtain ⟨hp,he⟩ := axial_works hb hl hg hQ hf h
  right
  rw [ite_eq_left hp]
  exact decide_eq_true he

