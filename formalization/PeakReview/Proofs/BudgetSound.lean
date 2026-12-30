module

public import PeakReview.Proofs.WidthBudget

/-! A depth certificate can exclude narrow undecided inputs and endpoint cuts in place of checking the whole subtree. The two obligations are logically separate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Depth

open Check


variable {w : Fin (n+1) → ℤ} {T : ℤ} {k : ℕ} {root c : Cell (n+1)}
  {f : Cell (n+1) → Option (Cell (n+1))}

def step (w : Fin (n+1) → ℤ) (f : Cell (n+1) → Option (Cell (n+1))) (x : Cell (n+1)) :=
  match f x with
  | none => Decision.close
  | some y => bisectI w y

def contracts (root : Cell (n+1)) (f : Cell (n+1) → Option (Cell (n+1))) : Prop :=
  ∀ x y, subcell root x → f x = some y → subcell x y

def excludes (w : Fin (n+1) → ℤ) (T : ℤ) (root : Cell (n+1))
    (f : Cell (n+1) → Option (Cell (n+1))) : Prop :=
  ∀ x y, subcell root x → f x = some y →
    ¬ narrow w T x ∧ 1 < length (y (pivotI w y))

theorem bounded (hw : ∀ i, 0 < w i) (hf : contracts root f) (hg : excludes w T root f)
    (hc : subcell root c) (hb : budget w T k c) :
    verifyTree (step w f) k c = true := by
  induction k generalizing c with
  | zero =>
    rw [verifyTree,step]
    cases he : f c with
    | none => rfl
    | some y => exact ((hg c y hc he).1 (hb.zero hw)).elim
  | succ k ih =>
    rw [verifyTree,step]
    cases he : f c with
    | none => rfl
    | some y =>
      have hy := hf c y hc he
      have h := (hg c y hc he).2
      let i := pivotI w y
      let m := ((y i).lo + (y i).hi)/2
      have hm : (y i).lo < m ∧ m < (y i).hi := by
        change 1 < (y i).hi-(y i).lo at h
        unfold m;omega
      have hs : subcell y y := fun j => ⟨le_rfl,(hy j).2.1,le_rfl⟩
      obtain ⟨hl,hr,_⟩ := cut hs 1 i m hm
      let l := Function.update y i ⟨(y i).lo,m⟩
      let r := Function.update y i ⟨m,(y i).hi⟩
      have bl : 2*length (l i) ≤ length (y i)+1 := by
        dsimp only [length,l,m]; rw [Function.update_self]; dsimp only; omega
      have br : 2*length (r i) ≤ length (y i)+1 := by
        dsimp only [length,r,m]; rw [Function.update_self]; dsimp only; omega
      have hm' := fun j => best w y j
      have h₁ := ih (sub_trans (sub_trans hc hy) hl) ((hb.reduce hy).drop hw hl i hm' bl)
      have h₂ := ih (sub_trans (sub_trans hc hy) hr) ((hb.reduce hy).drop hw hr i hm' br)
      have he' : bisectI w y = .branch l r := ite_eq_left hm
      dsimp only
      rw [he']
      exact Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩

theorem from_budget (hw : ∀ i, 0 < w i) (hf : contracts root f) (hg : excludes w T root f)
    (hr : subcell root root) (hb : budget w T k root) :
    verifyTree (step w f) k root = true :=
  bounded hw hf hg hr hb

