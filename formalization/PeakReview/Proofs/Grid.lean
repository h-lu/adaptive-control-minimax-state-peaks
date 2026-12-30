module

public import PeakReview.Proofs.IntegerSplit

/-! Integer interval operations as enclosures of scaled real numbers. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

theorem num (hn : 0 < N) : 0 < (N : ℝ) := Int.cast_pos.mpr hn
theorem nonneg (hn : 0 ≤ N) : 0 ≤ (N : ℝ) := by exact_mod_cast hn

theorem floor (hd : 0 < d) (he : (k : ℝ) ≤ a*d) : ((k/d : ℤ) : ℝ) ≤ a :=
  le_of_mul_le_mul_right ((by exact_mod_cast (outward k d hd).1 :
    ((k/d : ℤ) : ℝ)*d ≤ (k:ℝ)).trans he) (num hd)

theorem ceil (hd : 0 < d) (he : a*d ≤ (k : ℝ)) : a ≤ (roundUp k d : ℝ) :=
  le_of_mul_le_mul_right (he.trans (by exact_mod_cast (outward k d hd).2.2.2 :
    (k:ℝ) ≤ (roundUp k d : ℝ)*d)) (num hd)

theorem floor_le (hd : 0 < d) (k : ℤ) : ((k/d : ℤ) : ℝ) ≤ (k:ℝ)/d :=
  floor hd (div_mul_cancel₀ _ (num hd).ne').symm.le

theorem le_ceil (hd : 0 < d) (k : ℤ) : (k:ℝ)/d ≤ (roundUp k d : ℝ) :=
  ceil hd (div_mul_cancel₀ _ (num hd).ne').le

def sub (X Y : ZI) := X.lo ≤ Y.lo ∧ Y.hi ≤ X.hi
theorem sub.refl (X : ZI) : sub X X := ⟨le_rfl,le_rfl⟩
theorem sub.trans (h : sub X Y) (h' : sub Y Z) : sub X Z := ⟨h.1.trans h'.1,h'.2.trans h.2⟩
theorem sub.cap (X : ZI) (k) : sub X (capI X k) := ⟨le_rfl,min_le_left _ _⟩
theorem sub.raise (X : ZI) (k) : sub X (raiseI X k) := ⟨le_max_left _ _,le_rfl⟩

theorem bounds (h : holdsI N X a) : X.lo ≤ X.hi := Int.cast_le.mp (h.1.trans h.2)
theorem ok (h : holdsI N X a) : ordered X = true := decide_eq_true (bounds h)
theorem lo0 (h : magIn N X a) : 0 ≤ (X.lo : ℝ) := nonneg h.1
theorem hi0 (h : magIn N X a) : 0 ≤ (X.hi : ℝ) := nonneg (h.1.trans (bounds h.2))
theorem mult0 (h : magIn N X a) : 0 ≤ (N:ℝ)*a := (lo0 h).trans h.2.1
theorem value0 (hn : 0 < N) (h : magIn N X a) : 0 ≤ a :=
  nonneg_of_mul_nonneg_right (mult0 h) (num hn)
theorem value1 (hn : 0 < N) (h : holdsI N X a) (hh : X.hi ≤ N) : a ≤ 1 :=
  le_of_mul_le_mul_left (by rw [mul_one];exact h.2.trans (Int.cast_le.mpr hh)) (num hn)
theorem cap (h : holdsI N X a) (hm : (N:ℝ)*a ≤ k) : holdsI N (capI X k) a :=
  ⟨h.1,by simp only [capI,Int.cast_min];exact le_min h.2 hm⟩
theorem raise (h : holdsI N X a) (hm : (k:ℝ) ≤ N*a) : holdsI N (raiseI X k) a :=
  ⟨by simp only [raiseI,Int.cast_max];exact max_le h.1 hm,h.2⟩
theorem cap_mag (h : magIn N X a) (hm : (N:ℝ)*a ≤ k) : magIn N (capI X k) a :=
  ⟨h.1,cap h.2 hm⟩
theorem raise_mag (h : magIn N X a) (hm : (k:ℝ) ≤ N*a) : magIn N (raiseI X k) a :=
  ⟨h.1.trans (le_max_left _ _),raise h.2 hm⟩

theorem neg (h : holdsI N X a) : holdsI N (negI X) (-a) := by
  simp only [negI,holdsI,Int.cast_neg,mul_neg,neg_le_neg_iff]
  exact h.symm

def orient (p : Bool) (u : ℝ) := if p then u else -u
theorem signed (h : holdsI N X a) (p : Bool) : holdsI N (signedI p X) (orient p a) := by
  cases p
  · exact neg h
  exact h

theorem diff (h : holdsI N X a) (h' : holdsI N Y b) : holdsI N (minusI X Y) (a-b) := by
  simp only [minusI,holdsI,Int.cast_sub,mul_sub]
  exact ⟨sub_le_sub h.1 h'.2,sub_le_sub h.2 h'.1⟩

theorem absolute (hn : 0 < N) (h : holdsI N X a) : magIn N (absI X) |a| := by
  refine ⟨le_max_left _ _,?_⟩
  simp only [holdsI,absI,Int.cast_max,Int.cast_neg,Int.cast_zero,(show (N:ℝ)*|a| = |(N:ℝ)*a| by rw [abs_mul,abs_of_pos (num hn)])]
  exact ⟨max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _))
    ((neg_le_neg h.2).trans (neg_le_abs _))),abs_le'.mpr
      ⟨h.2.trans (le_max_right _ _),(neg_le_neg h.1).trans (le_max_left _ _)⟩⟩

