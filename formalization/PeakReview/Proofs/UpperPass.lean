module

public import PeakReview.Proofs.UpperFast

/-! The two high-slope passes preserve both early exits and the final continuation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace FastBox

open Plane.Coeff

namespace Upper

variable (B : Upper)

def iterate (M : Fr) (k : Fr → Option HighClose) : Option HighClose :=
  if M ≤ 0 then some .empty
  else if B.zeta M < 0 then some .empty
  else if B.zeta M < 3/4 then k (min M (4/3+4/3*(4/3)*B.zeta M))
  else k M

def accept : Option HighClose :=
  if T < B.f*B.s+B.e*B.t then some .old
  else if B.S < B.s ∨ B.H < B.t then some .state
  else if 1 ≤ 2*B.e ∧ 1 < B.s then
    B.iterate B.M₀ (fun M => B.iterate M B.tail)
  else B.tail B.M₀

theorem run (M : Fr) (k : Fr → Option HighClose) :
    (B.iterate M k = some .empty ∧
      B.ref.iterate (none,M.val) = .done (some (some .empty), M.val)) ∨
    ∃ U, B.iterate M k = k U ∧ B.ref.iterate (none,M.val) = .yield (none,U.val) := by
  simp only [iterate,High.Box.iterate,Fr.le,Fr.lt,Fr.div,number0,number3,number4,zeta_val]
  split
  · exact .inl ⟨rfl,rfl⟩
  split
  · exact .inl ⟨rfl,rfl⟩
  split
  · right
    exact ⟨min M (4/3+4/3*(4/3)*B.zeta M),rfl,by simp⟩
  exact .inr ⟨M,rfl,rfl⟩

theorem exits {A : High.Box} {M : ℚ}
    (ht : ¬High.Box.T < A.f*A.s+A.e*A.t) (hz : ¬(A.S < A.s ∨ A.H < A.t))
    (he : 1 ≤ 2*A.e ∧ 1 < A.s) (hl : A.loop = (some (some .empty),M)) :
    A.accept = some .empty := by
  rw [High.Box.accept,ite_eq_right ht,ite_eq_right hz,ite_eq_left he]
  dsimp (config := { instances := true }) only [Id.run,Bind.bind,Pure.pure,Id.instMonad,
    High.Box.loop,High.Box.iterate] at hl ⊢
  rw [hl]

theorem loop_exit {A : High.Box} {r : High.Box.PassState}
    (h₁ : A.iterate (none,A.M₀) = .done r ∨
        ∃ a, A.iterate (none,A.M₀) = .yield a ∧ A.iterate a = .done r) : A.loop = r := by
  rw [High.Box.loop,Std.Legacy.Range.forIn_eq_forIn_range']
  change Id.run (forIn [0,1] (none,A.M₀) (fun _ a => pure (A.iterate a))) = r
  rcases h₁ with h|⟨a,h,g⟩
  · simp only [List.forIn_cons,h,Id.run,Bind.bind,Pure.pure]
  simp only [List.forIn_cons,h,g,Id.run,Bind.bind,Pure.pure]

theorem correct : B.accept = highLeaf (read B.c) := by
  rw [show highLeaf (read B.c) = B.ref.accept from B.ref.agree]
  unfold accept
  simp only [Fr.lt,Fr.le,Fr.add,Fr.mul,number1,number2,T_val,f_val,e_val,s_val,t_val,S_val,H_val]
  split
  next h => rw [High.Box.accept,ite_eq_left h]; rfl
  next ht =>
    split
    next h => rw [High.Box.accept,ite_eq_right ht,ite_eq_left h]; rfl
    next hz =>
      split
      next he =>
        rcases B.run B.M₀ (fun M => B.iterate M B.tail) with ⟨h,h₁⟩|⟨U,h,h₁⟩
        · rw [M₀_val] at h₁
          exact h.trans (exits ht hz he (loop_exit (.inl h₁))).symm
        rw [M₀_val] at h₁
        rw [h]
        rcases B.run U B.tail with ⟨h,h₂⟩|⟨V,h,h₂⟩
        · exact h.trans (exits ht hz he (loop_exit (.inr ⟨_,h₁,h₂⟩))).symm
        exact h.trans ((B.tail_val V).trans (High.accept_loop ht hz he
          (High.loop_done h₁ h₂)).symm)
      next he => rw [High.accept_base ht hz he,tail_val,M₀_val]

