module

public import PeakReview.Proofs.ParameterFace
public import PeakReview.Proofs.DirectionCases

/-! Bounds at entry to domains one and two, including the effects of parameter truncation. -/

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


def middle (i : Fin 32) : Prop := i.val/8 = 1 ∨ i.val/8 = 2

structure Frame (i : Fin 32) (c t : Cell 9) (u : E7.Last) : Prop extends Live i c t u where
  mid : middle i
  initial : subcell (termRoot i) c

structure Small (i : Fin 32) (c t : Cell 9) (u : E7.Last) : Prop extends Frame i c t u where
  thin : Depth.narrow W 250 c

theorem norm_req {k : ℤ} (h : rayOK (minNormI P k)) : k ≤ upper P := by
  by_contra! hl
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hl
  simp only [rayOK,minNormI,ha,hb,ite_true,Bool.and_eq_true,ordered,raiseI,
    decide_eq_true_eq] at h
  omega

theorem keep_lo (p : Prop) [Decidable p] (Z : ZI) (k : ℤ) :
    (if p then capI Z k else Z).lo = Z.lo := by split <;> rfl

theorem one_req (h : termStart 1 P Q Z = some (P',Q',Z')) :
    N₀ ≤ upper P ∧ upper P' ≤ roundUp (N₀*N₀) Z'.lo ∧
    2*N₀ ≤ Q.x.hi+Q.y.hi ∧ Z'.lo ≤ 2*(upper Q-N₀) := by
  simp only [termStart,show ¬ (1:ℕ)=2 by decide,↓reduceIte] at h
  obtain ⟨hzv,he⟩ := keepGuard.mp h
  obtain ⟨hz,hv⟩ := Bool.and_eq_true_iff.mp hzv
  obtain ⟨ho,he⟩ := keepGuard.mp he
  obtain ⟨_,ho⟩ := Bool.and_eq_true_iff.mp ho
  have ht := of_decide_eq_true ho
  rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  refine ⟨(norm_req hz).trans (upper_mono (subLimit ..)),?_,of_decide_eq_true hv,?_⟩
  · apply (upper_mono (subNorm ..)).trans
    simp only [capI,show ∀ (p : Prop) [Decidable p] (k : ℤ),
      (if p then ZI.mk Z.lo (min Z.hi k) else Z).lo = Z.lo from fun p _ k => keep_lo p Z k]
    exact max_le (min_le_right ..) (min_le_right ..)
  · apply ht.trans
    apply (min_le_right ..).trans
    apply mul_le_mul_of_nonneg_left _ (by decide)
    exact sub_le_sub_right (upper_mono ((subSum ..).trans (subNorm ..))) _

theorem two_req (h : termStart 2 P Q Z = some (P',Q',Z')) :
    0 < upper P ∧ N₀*N₀/upper P ≤ Z'.lo ∧
    upper P' ≤ roundUp (3*N₀*N₀) (2*N₀-Z'.hi) ∧ N₀ ≤ upper Q := by
  dsimp only [termStart,ite_true] at h
  obtain ⟨hu,he⟩ := keepGuard.mp h
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨ho,he⟩ := keepGuard.mp he
  obtain ⟨_,hv⟩ := Bool.and_eq_true_iff.mp ho
  rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  refine ⟨hu,le_max_right ..,(upper_mono (subNorm ..)).trans ?_,norm_req hv⟩
  exact max_le (min_le_right ..) (min_le_right ..)

theorem root_limits (i : Fin 32) (hi : middle i) :
    (∀ j, 0 ≤ (termRoot i j).lo) ∧
    (termRoot i 0).hi ≤ 2516583 ∧ (termRoot i 1).hi ≤ 2516583 ∧
    (termRoot i 2).hi ≤ 6081742 ∧ (termRoot i 3).hi ≤ 6081742 ∧
    (termRoot i 4).hi ≤ 12949916 ∧ (termRoot i 5).hi ≤ 12949916 ∧
    (termRoot i 6).hi = N₀ ∧ (termRoot i 7).hi = N₀ ∧
    (termRoot i 8).lo = N₀/2 ∧ (termRoot i 8).hi = 3*N₀/4 := by
  rcases hi with h|h <;> unfold termRoot <;> rw [h] <;> decide

