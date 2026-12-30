module

public import PeakReview.Proofs.PolarValues

/-! Separate affinity in both copies of x and in y, including the multiplier column. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

variable {z : SecKey} {w : SectionData} {i j : Fin 2} {g p q x y : ℝ}

variable {m : Multiplier} {s : Simplex 5} {root : SectionRoot} {v : Vec 5}
  {a b : Polarized} {t r : ℝ} {d ss : ℤ} {Q : Poly5}

variable {X Y X' Y' : Value} {x' : ℝ} {alt : Bool}

theorem mix_same (X : Value) (t : ℝ) : mix t X X = X := by simp only [mix,same]

def changes (X Y : Value) (x : ℝ) (X' Y' : Value) (x' : ℝ) :=
  (Y = Y' ∧ x = x') ∨ (X = X' ∧ x = x') ∨ (X = X' ∧ Y = Y')

theorem charges_mix (z : SecKey) (w : SectionData) (t : ℝ) (h : changes X Y x X' Y' x') :
    charges z w (mix t X X') (mix t Y Y') (interp t x x') =
    interp t (charges z w X Y x) (charges z w X' Y' x') := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [charges,leftTerm,rightTerm,mix,interp] <;> ring

set_option maxHeartbeats 800000 in
theorem credit_mix (z : SecKey) (w : SectionData) (alt : Bool) (t : ℝ)
    (h : changes X Y x X' Y' x') :
    credit z w alt (mix t X X') (mix t Y Y') (interp t x x') =
    interp t (credit z w alt X Y x) (credit z w alt X' Y' x') := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases alt <;> by_cases hi : z.row = 0 <;>
    simp only [credit,leftTerm,rightTerm,chosen,hi,ite_true,ite_false,Bool.false_eq_true,
      mix,interp] <;> ring

theorem extra_length (z : SecKey) (w : SectionData) (X Y : Value) (x : ℝ) :
    (extra z w X Y x).length = (extras z w).length := by
  unfold extra extras;split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
theorem extra_mix (z : SecKey) (w : SectionData) (t : ℝ) (h : changes X Y x X' Y' x') :
    extra z w (mix t X X') (mix t Y Y') (interp t x x') =
    List.zipWith (interp t) (extra z w X Y x) (extra z w X' Y' x') := by
  by_cases hf : z.family = .large
  · simp [extra,hf,mix,interp];and_intros <;> ring
  by_cases he : z.family = .wide ∧ z.special = false
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> by_cases hi : z.row = 0 <;>
      simp [extra,he,chosen,hi,low,mix,interp,rightTerm] <;> constructor <;> ring
  rw [extra,extra,extra]
  simp only [ite_eq_right hf,ite_eq_right he,List.zipWith_nil_left]

theorem side_mix {l u : List ℝ} (m : Multiplier) (t : ℝ) (hl : l.length = u.length) :
    side m (List.zipWith (interp t) l u) id =
    interp t (side m l id) (side m u id) := by
  simp only [side,List.getElem?_zipWith]
  split
  · exact (same ..).symm
  by_cases h : m.column-2 < l.length
  · rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (hl ▸ h : m.column-2 < u.length)]
    rfl
  rw [List.getElem?_eq_none (by omega : l.length ≤ m.column-2),
    List.getElem?_eq_none (by omega : u.length ≤ m.column-2)]
  exact (same ..).symm

theorem expression_mix (z : SecKey) (w : SectionData) (m : Multiplier) (t : ℝ)
    (h : changes X Y x X' Y' x') :
    expression z w m (mix t X X') (mix t Y Y') (interp t x x') =
      interp t (expression z w m X Y x) (expression z w m X' Y' x') := by
  unfold expression objective cost
  rw [charges_mix z w t h,credit_mix z w _ t h,extra_mix z w t h,side_mix _ _
    (by rw [extra_length,extra_length])]
  simp only [equality,mix,interp]
  ring

