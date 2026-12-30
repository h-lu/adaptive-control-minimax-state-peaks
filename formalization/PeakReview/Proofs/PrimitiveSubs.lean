module

public import PeakReview.Proofs.BudgetSound
public import PeakReview.Proofs.TerminalLocal

/-! Inclusion of endpoints in successful projection and initial cuts, independently of any real witness. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Depth

open Check

open E7

variable {P Q T P' Q' T' : Ray} {X Y Z X' Y' Z' : ZI} {N r g : ℤ} {D : ℕ} {c : Cell 9}

theorem keepGuard {α : Type} {z : α} {o : Option α} {p : Prop} [Decidable p] :
    (do guard p; o) = some z ↔ p ∧ o = some z := by
  by_cases hp : p <;> simp [guard,hp]

theorem subNarrow (N : ℤ) (x a y b : ZI) (s : Bool) (r : ℤ) :
    sub x (narrowI N x a y b s r) := by
  dsimp only [narrowI]
  split
  · apply sub.trans _ (sub.cap ..)
    split
    · exact sub.raise .. 
    exact sub.refl _
  split
  · exact sub.raise ..
  exact sub.refl _

theorem subContract (he : contractI N P X Y r = some (P',X',Y')) :
    raySub P P' ∧ sub X X' ∧ sub Y Y' ∧ rayOK P' ∧ ordered X' ∧ ordered Y' := by
  dsimp only [contractI] at he
  obtain ⟨hx,h⟩ := keepGuard.mp he
  obtain ⟨hy,h⟩ := keepGuard.mp h
  obtain ⟨ha,h⟩ := keepGuard.mp h
  obtain ⟨hb,h⟩ := keepGuard.mp h
  rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨⟨subNarrow ..,subNarrow ..,rfl⟩,subNarrow ..,subNarrow ..,
    Bool.and_eq_true_iff.mpr ⟨hx,hy⟩,ha,hb⟩

theorem subNorm (P : Ray) (r : ℤ) : raySub P (minNormI P r) := by
  refine ⟨?_,?_,rfl⟩ <;> dsimp only [minNormI] <;> split
  all_goals first | exact sub.raise .. | exact sub.refl _

theorem subSum (P : Ray) (r : ℤ) : raySub P (minSumI P r) :=
  ⟨sub.raise ..,sub.raise ..,rfl⟩

theorem subLimit (P : Ray) (r : ℤ) : raySub P (limitRay P r) :=
  ⟨sub.cap ..,sub.cap ..,rfl⟩

theorem subStart (h : termStart D P Q Z = some (P',Q',Z')) :
    raySub P P' ∧ raySub Q Q' ∧ sub Z Z' ∧ ordered Z' := by
  dsimp only [termStart] at h
  split at h
  · obtain ⟨_,h⟩ := keepGuard.mp h
    obtain ⟨hq,h⟩ := keepGuard.mp h
    obtain ⟨_,h⟩ := keepGuard.mp h
    rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    refine ⟨(subLimit ..).trans (subNorm ..),subNorm ..,?_,hq⟩
    apply sub.trans _ (sub.raise ..)
    split
    · exact sub.raise ..
    exact sub.refl _
  obtain ⟨_,h⟩ := keepGuard.mp h
  obtain ⟨hq,h⟩ := keepGuard.mp h
  rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨?_,(subSum ..).trans (subNorm ..),?_,(Bool.and_eq_true_iff.mp hq).2⟩
  · split
    · exact (subLimit ..).trans (subNorm ..)
    exact raySub.refl _
  apply sub.trans _ (sub.cap ..)
  split
  · split
    · exact sub.cap ..
    exact sub.refl _
  exact sub.raise ..

