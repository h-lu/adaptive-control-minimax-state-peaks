module

public import PeakReview.Proofs.StrictFailure

/-! Monotonicity and upper bounds for the raw and directed supports in a surviving contraction. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


variable {R S p q a b r s : ℝ} {k j f l : ℤ} {pos : Bool}


variable {m y A₁ B₁ : ℤ} {D : E7.Panel}

theorem up_mono (hd : 0 < k) (h : f ≤ j) : roundUp f k ≤ roundUp j k :=
  neg_le_neg (Int.ediv_le_ediv hd (neg_le_neg h))

theorem slab_cut (P Q : Ray) (y m A B : ℤ) :
    slabBound N₀ 1 P Q y m A B ≤ roundUp (A*P.x.hi+B*P.y.hi) N₀ ∧
    (0 < Q.x.lo → slabBound N₀ 1 P Q y m A B ≤ roundUp (m*P.x.hi+B*y) Q.x.lo) ∧
    (0 < Q.y.lo → slabBound N₀ 1 P Q y m A B ≤ roundUp (m*P.y.hi+A*y) Q.y.lo) := by
  simp only [slabBound,one_mul,mul_one]
  split <;> split <;> omega

theorem slab_simple (P Q : Ray) (y m : ℤ) :
    slabBound N₀ 1 P Q y m N₀ N₀ ≤ P.x.hi+P.y.hi := by
  apply (slab_cut ..).1.trans
  rw [← mul_add,mul_comm N₀,roundUp,← neg_mul,Int.mul_ediv_cancel _ (by decide),neg_neg]

theorem slab_mono (hx : 0 ≤ P.x.hi) (hy : 0 ≤ P.y.hi) (hd : 0 ≤ y)
    (hm : k ≤ m) (ha : A₁ ≤ N₀) (hb : B₁ ≤ N₀) :
    slabBound N₀ 1 P Q y k A₁ B₁ ≤ slabBound N₀ 1 P Q y m N₀ N₀ := by
  have he := up_mono (show 0 < N₀ by decide)
    (add_le_add (mul_le_mul_of_nonneg_right ha hx) (mul_le_mul_of_nonneg_right hb hy))
  have h₁ := add_le_add (mul_le_mul_of_nonneg_right hm hx) (mul_le_mul_of_nonneg_right hb hd)
  have h₂ := add_le_add (mul_le_mul_of_nonneg_right hm hy) (mul_le_mul_of_nonneg_right ha hd)
  simp only [slabBound,one_mul,mul_one]
  by_cases hl : 0 < Q.x.lo <;> by_cases hu : 0 < Q.y.lo <;> simp only [hl,hu,↓reduceIte]
  · exact min_le_min (min_le_min he (up_mono hl h₁)) (up_mono hu h₂)
  · exact min_le_min he (up_mono hl h₁)
  · exact min_le_min he (up_mono hu h₂)
  exact he

theorem first_cut (D : E7.Panel) : D.first ≤ D.rawF := by
  unfold Panel.first olderI
  split <;> exact min_le_left ..
theorem second_cut (D : E7.Panel) : D.second ≤ D.rawS := by
  unfold Panel.second olderI
  split <;> exact min_le_left ..
theorem star_cut (D : E7.Panel) : D.star ≤ D.rawP := by
  unfold Panel.star olderI
  split <;> exact min_le_left ..

theorem first_simple (D : E7.Panel) : D.first ≤ D.L.x.hi+D.L.y.hi :=
  (first_cut D).trans (slab_simple ..)
theorem second_simple (D : E7.Panel) : D.second ≤ D.L.x.hi+D.L.y.hi :=
  (second_cut D).trans (slab_simple ..)

theorem both_cut (u : E7.Last) (a b d : ℤ) : u.both a b d ≤ a := by
  unfold Last.both;split
  · exact min_le_left ..
  exact le_rfl

theorem F₂_le (u : E7.Last) : u.F₃ ≤ min u.F₁ u.two.star :=
  (min_le_left ..).trans (both_cut ..)
theorem G₂_le (u : E7.Last) : u.G₃ ≤ min u.G₁ u.two.second :=
  (min_le_left ..).trans (both_cut ..)

theorem G_L (u : E7.Last) : u.G₃ ≤ u.two.second := (G₂_le _).trans (min_le_right ..)

theorem F_cut (u : E7.Last) : u.F₃ ≤ u.two.rawP ∧
    u.F₃ ≤ slabBound N₀ 1 u.x u.S.w.v u.yhi u.hr u.S.w.A u.S.w.B :=
  le_min_iff.mp ((F₂_le _).trans (min_le_left ..))

theorem G_cut (u : E7.Last) : u.G₃ ≤ u.two.rawS ∧
    u.G₃ ≤ slabBound N₀ 1 u.x u.S.w.v u.yhi u.j N₀ N₀ :=
  le_min_iff.mp ((G₂_le _).trans (min_le_left ..))

theorem absHi (h : ordered I) : 0 ≤ (absI I).hi := by
  have h' := of_decide_eq_true h
  simp only [absI];omega

namespace Small
variable (h : Small i c t u)
include h

theorem star_le : u.two.rawP ≤ u.two.rawF := by
  apply slab_mono h.viewX.x.hi h.viewX.y.hi (absHi h.xz)
  · exact sub_le_self _ (Int.ediv_nonneg h.projZ.1 (by decide))
  · exact sub_le_self _ (Int.ediv_nonneg h.actA.lo (by decide))
  exact sub_le_self _ (Int.ediv_nonneg h.actB.lo (by decide))

theorem F_U : u.F₃ ≤ u.two.rawF := (F_cut _).1.trans h.star_le
theorem U0 : 0 ≤ u.two.rawF := h.F0.trans h.F_U
theorem L0 : 0 ≤ u.two.second := h.failed.2.1.trans (G_L _)

