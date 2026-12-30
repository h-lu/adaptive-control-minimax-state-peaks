module

public import PeakReview.Proofs.SliceWidths
public import PeakReview.Proofs.ZoneData

/-! Signed coordinates for D. The first difference and second response retain their signs until a key is chosen. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

structure Chart where
  p : ℝ
  k : ℝ
  q : ℝ
  a : ℝ
  b : ℝ
  x : ℝ
  y : ℝ

namespace Chart

variable {v : Chart} {g : ZoneFamily} {l : Fin 2} {r w : ℝ}

def u (v : Chart) := v.k*v.b
def diff (v : Chart) := |v.a-v.u|
def height (v : Chart) := max |v.a| (max v.u v.diff)
def total (v : Chart) := 1+v.k+v.p
def s (v : Chart) := (v.a*v.x-v.b*v.y)/v.p
def X (v : Chart) := v.x/v.p
def Y (v : Chart) := v.y/v.p
def η (v : Chart) := |v.k*v.x-v.y|/v.p
def sign (v : Chart) : Orientation :=
  if v.u ≤ v.a then .pp else if 0 ≤ v.a then .mp else .mm
def order (v : Chart) : Fin 3 :=
  if v.y ≤ 0 then 2 else if v.k*v.x ≤ v.y then 0 else 1
def key (v : Chart) (g : ZoneFamily) (l : Fin 2) : SecKey := ⟨g,v.sign,v.order,l⟩
def data (v : Chart) : SectionData := ⟨v.p,v.k,v.u,v.diff,v.x,|v.y|,v.q,v.s⟩

structure Bounds (v : Chart) : Prop where
  p : 0 < v.p
  p₁ : v.p ≤ 1
  k₀ : 0 ≤ v.k
  k₁ : v.k ≤ 1
  q : v.q ≤ 1/2
  a : |v.a| ≤ 1
  b : 0 ≤ v.b
  b₁ : v.b ≤ 1
  x : 0 ≤ v.x
  diff : v.diff ≤ v.p
  s : |v.s| ≤ v.q

theorem Bounds.u₀ (h : Bounds v) : 0 ≤ v.u := mul_nonneg h.k₀ h.b
theorem Bounds.u₁ (h : Bounds v) : v.u ≤ v.k := mul_le_of_le_one_right h.k₀ h.b₁

theorem high (hu : 0 ≤ v.u) : 2*v.height = |v.a|+v.u+v.diff := by
  unfold height diff
  rcases le_total v.u v.a with h|h
  · rw [abs_of_nonneg (hu.trans h),abs_of_nonneg (sub_nonneg.mpr h),
      max_eq_left (show max v.u (v.a-v.u) ≤ v.a from max_le h (by linarith))];ring
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  rcases le_total 0 v.a with h'|h'
  · rw [abs_of_nonneg h',max_eq_left (show -(v.a-v.u) ≤ v.u by linarith),max_eq_right h];ring
  rw [abs_of_nonpos h',max_eq_right (show v.u ≤ -(v.a-v.u) by linarith),
    max_eq_right (by linarith)];ring

theorem alpha (hu : 0 ≤ v.u) (g : ZoneFamily) (l : Fin 2) :
    v.data.a (v.key g l) = |v.a| ∧ ((v.key g l).e:ℝ)*|v.a| = v.a := by
  simp only [data,SectionData.a,key,SecKey.e,SecKey.σ,sign,diff]
  split
  · next h => simp [abs_of_nonneg (hu.trans h),abs_of_nonneg (sub_nonneg.mpr h)]
  next h =>
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    split
    · next ha => simp [abs_of_nonneg ha]
    next ha => simp [abs_of_nonpos (le_of_not_ge ha)]

theorem beta (h : 0 < v.k) : v.data.b = v.b := by
  rw [SectionData.b];exact mul_div_cancel_left₀ v.b h.ne'

theorem eps (v : Chart) (g : ZoneFamily) (l : Fin 2) :
    ((v.key g l).ε:ℝ)*|v.y| = v.y := by
  simp only [key,SecKey.ε,order]
  split
  · next h => simp [abs_of_nonpos h]
  next h => split <;> simp [abs_of_pos (lt_of_not_ge h)]

theorem eta (v : Chart) (g : ZoneFamily) (l : Fin 2) :
    v.data.η (v.key g l) = v.η := by
  change |v.k*v.x-((v.key g l).ε:ℝ)*(|v.y|)| / v.p = _
  rw [eps];rfl

theorem h_eq (hu : 0 ≤ v.u) (g : ZoneFamily) (l : Fin 2) :
    v.data.h (v.key g l) = v.height := by
  rw [SectionData.h,(alpha hu g l).1];rfl

theorem count (v : Chart) (g : ZoneFamily) (l : Fin 2) :
    ((v.key g l).ν : ℝ) = if g = .wide then 2 else 1 := by
  by_cases h : g = .wide <;> simp [SecKey.ν,key,h]

