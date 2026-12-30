module

public import PeakReview.Proofs.QuickCut

/-! Success of the four sequential projection cuts forces one specific tuple of nonnegative endpoints. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


structure Reduced where
  p : Duo
  a : Band
  b : Band
  extra : Bool

def Reduced.good (u : Reduced) := u.p.good && u.a.good && u.b.good && u.extra

def Reduced.val (u : Reduced) (s : Bool) := (u.p.val s,u.a.val,u.b.val)

def shrink (p : Duo) (a b : Band) (s : Bool) (c : ℕ) : Reduced :=
  let x := trim p.x a p.y b s c
  let y := trim p.y b x a s c
  let j := trim a x b y s c
  let k := trim b y j x s c
  ⟨⟨x,y⟩,j,k,s || (viable a p.y b s c && viable b x a s c &&
      viable x b y s c && viable y j x s c)⟩

theorem below (v a w b : Band) (s : Bool) (c : ℕ) : (trim v a w b s c).h ≤ v.h := by
  simp only [trim,ceiling,Bool.cond_eq_ite,small_nat]
  split
  · exact le_rfl
  exact min_le_left _ _

theorem guard_some {α : Type} {z : α} {o : Option α} {p : Prop} [Decidable p] :
    (do guard p; o) = some z ↔ p ∧ o = some z := by
  by_cases hp : p <;> simp [guard,hp]

variable {N r : ℕ} {s : Bool} {p : Duo} {a b : Band}

theorem shrink_val {y : Ray × ZI × ZI}
    (h : contractI N (p.val s) a.val b.val r = some y) :
    (shrink p a b s (N *ₙ r)).good ∧ y = (shrink p a b s (N *ₙ r)).val s := by
  dsimp only [contractI,Duo.val] at h
  obtain ⟨hx,h⟩ := guard_some.mp h
  obtain ⟨ex,sx⟩ := trim_eq _ _ _ _ _ _ _ hx
  rw [ex,good_val] at hx
  rw [ex] at h
  obtain ⟨hy,h⟩ := guard_some.mp h
  obtain ⟨ey,sy⟩ := trim_eq _ _ _ _ _ _ _ hy
  rw [ey,good_val] at hy
  rw [ey] at h
  obtain ⟨ha,h⟩ := guard_some.mp h
  obtain ⟨ea,sa⟩ := trim_eq _ _ _ _ _ _ _ ha
  rw [ea,good_val] at ha
  rw [ea] at h
  obtain ⟨hb,h⟩ := guard_some.mp h
  obtain ⟨eb,sb⟩ := trim_eq _ _ _ _ _ _ _ hb
  rw [eb,good_val] at hb
  rw [eb,Option.pure_def,Option.some.injEq] at h
  exact ⟨by simp only [shrink,Reduced.good,Duo.good,hx,hy,ha,hb,sx,sy,sa,sb,
    Bool.true_and,Bool.or_true],h.symm⟩

theorem from_shrink {c : ℕ} (h : (shrink p a b s c).good) :
    (shrink p a b s c).a.l ≤ a.h ∧ (shrink p a b s c).b.l ≤ b.h ∧
    (shrink p a b s c).a.h ≤ a.h ∧ (shrink p a b s c).b.h ≤ b.h := by
  simp only [Reduced.good,Band.good,Bool.and_eq_true,Nat.ble_eq] at h
  have ha : (shrink p a b s c).a.h ≤ a.h := below _ _ _ _ _ _
  have hb : (shrink p a b s c).b.h ≤ b.h := below _ _ _ _ _ _
  exact ⟨h.1.1.2.trans ha,h.1.2.trans hb,ha,hb⟩

