module

public import PeakReview.PlanarProof.LiftRows
public import PeakReview.Proofs.DirectionValues

/-! A single list of necessary polynomial inequalities and coordinate
bounds. The first row pays for rounding dual multipliers using a uniform
estimate proved from the actual real coordinates. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof
open Mesh.Dual

structure Sheet where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  rows : List Quad

namespace Sheet

def seed (s : Sheet) : Box := fun e => bif up e then s.hi (idx e) else s.lo (idx e)
def table (s : Sheet) := Directions.buffer :: s.rows
def Fits (s : Sheet) (p : Mesh.Dual.Point) :=
  ∀ i, i < 32 → (s.lo i : ℝ) ≤ scale*p i ∧ scale*p i ≤ s.hi i

def Clear (s : Sheet) (b : Box) : Prop :=
  ∀ p, Proper p → Satisfies p s.table → Inside p b → False

def Closed (s : Sheet) := s.Clear s.seed

variable {p : Mesh.Dual.Point} {s : Sheet} {b : Box}

theorem Clear.test (a : Plan) (h : Lift.check s.table a b) : s.Clear b :=
  fun _ hp hl hb => Lift.check_ok hp hl hb h

theorem Clear.join (i k : ℕ) (hl : s.Clear (setHi b i k)) (hr : s.Clear (setLo b i k)) :
    s.Clear b := by
  intro p hp hg hb
  exact (hb.split i k).elim (hl p hp hg) (hr p hp hg)

theorem Fits.inside (h : s.Fits p) : Inside p s.seed := by
  intro e he
  obtain ⟨h₁,h₂⟩ := h _ (index_lt he)
  unfold delta seed
  cases up e
  · exact sub_nonneg.mpr h₁
  exact neg_nonneg.mpr (sub_nonpos.mpr h₂)

theorem Fits.proper (h : s.Fits p) (h₀ : p 0 = 1) (h₁ : ∀ i, 32 ≤ i → p i = 0) :
    Proper p := by
  refine ⟨?_,h₀⟩
  intro i
  rcases lt_or_ge i 32 with hi|hi
  · exact nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans (h i hi).1)
      (by norm_num [scale])
  exact (h₁ i hi).ge

theorem Fits.buffer (h : s.Fits p) (hp : Proper p)
    (hm : ∀ i : Fin 32, s.hi i.val ≤ 5*scale) :
    0 ≤ Directions.buffer.val p := by
  have aux (k : ℕ) (hk : k < 32) :
      0 ≤ (Directions.allVars k).val p ∧ (Directions.allVars k).val p ≤ 5*(k:ℝ) := by
    induction k with
    | zero => simp [Directions.allVars,Mesh.Normal.l_smul]
    | succ k ih =>
      have ht := ih (by omega)
      have hv := (h (k+1) hk).2.trans (Nat.cast_le (α := ℝ) |>.mpr (hm ⟨k+1,hk⟩))
      have hl := hp.nonneg (k+1)
      change 0 ≤ (Directions.allVars k).val p + p ((k+1)%32) ∧
        (Directions.allVars k).val p + p ((k+1)%32) ≤ _
      rw [Nat.mod_eq_of_lt hk]
      norm_num [scale] at hv ⊢
      constructor <;> linarith
  have ha := aux 31 (by decide)
  change 0 ≤ ((32768:ℕ):ℝ)*p (0%32) - (Directions.allVars 31).val p -
    (Directions.allVars 31).val p * (Directions.allVars 31).val p
  norm_num [hp.one] at ha ⊢
  nlinarith

theorem Closed.reject (h : s.Closed) (hp : Proper p) (hb : s.Fits p)
    (hm : ∀ i : Fin 32, s.hi i.val ≤ 5*scale) (hg : Satisfies p s.rows) : False := by
  apply h p hp _ hb.inside
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact hb.buffer hp hm
  exact hg t ht

end Sheet
end StatePeaks.Proof.PlanarProof
