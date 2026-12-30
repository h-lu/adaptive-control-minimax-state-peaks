module

public import PeakReview.Proofs.Cofactor

/-! Changing an unused row while preserving the whole preceding history. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem path_preserved {K : Policy n} {A B : Plant n} {w w' : Noise n}
    {x : Vec n} {t : ℕ} (ha : ∀ j < t, B *ᵥ state K A w x j = A *ᵥ state K A w x j)
    (hw : ∀ j < t, w' j = w j) : path K B w' x t = path K A w x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [path_succ, path_succ, state_succ, state_succ,
      ih (fun i h => ha i (by omega)) (fun i h => hw i (by omega)),
      hw t (by omega)]
    have he : state K B w' x t = state K A w x t :=
      congrArg lastState (ih (fun i h => ha i (by omega)) (fun i h => hw i (by omega)))
    rw [he, ha t (by omega)]

theorem dot_axis (v : Vec n) (k : Fin n) : v ⬝ᵥ axis k = v k := by
  simp [axis,dotProduct]

theorem dot_outer (v : Vec n) : v ⬝ᵥ outer v = ∑ j, |v j| := by
  apply Finset.sum_congr rfl
  intro j _
  exact (mul_comm _ _).trans (outward_mul _)

namespace Attack

variable {D : ℝ} {K : Policy n} {A : Plant n} {w : Noise n} {t : ℕ}
  {x x' : ℕ → Vec n}

theorem minor_congr (h : ∀ j ≤ t, x' j = x j) (r : Fin t → Fin n) :
    minor x' r = minor x r := by
  unfold minor
  have hh : hist x' t = hist x t := by
    ext i j
    simp only [hist,of_apply,h _ (Nat.sub_le _ _)]
  rw [hh]

theorem largest_congr (h : ∀ j ≤ t, x' j = x j) : largest x' t = largest x t :=
  iSup_congr (fun r => congrArg (fun a : ℝ => |a|) (minor_congr h r))

theorem grad_congr (h : ∀ j ≤ t, x' j = x j) (r : Fin (t+1) → Fin n) :
    gradient x' r = gradient x r := by
  funext l
  simp only [gradient, cof, minor_congr h]

theorem outside {r : Fin t → Fin n} (ht : t < n) : ∃ k : Fin n, ∀ i, r i ≠ k := by
  by_contra! h
  have hs : Function.Surjective r := h
  have := Fintype.card_le_of_surjective r hs
  simp at this
  omega

/-- One irreversible choice for a formerly zero row. The sign of the old
command need only be evaluated on the unchanged prefix. -/
theorem assign (hD : 0 ≤ D) (ha : fits (prior n D) A) (hw : legal w)
    {k : Fin n} (hk : A k = 0) (v c : Vec n) (hv : ‖v‖ ≤ 1)
    (ho : ∀ j < t, v ⬝ᵥ state K A w 0 j = 0) (hp : 0 ≤ v ⬝ᵥ state K A w 0 t) :
    ∃ (B : Plant n) (w' : Noise n), fits (prior n D) B ∧ legal w' ∧
      (∀ j ≤ t, state K B w' 0 j = state K A w 0 j) ∧ (∀ i, i ≠ k → B i = A i) ∧
      |c k| * D * (v ⬝ᵥ state K A w 0 t) + (∑ j, |c j|) ≤ |c ⬝ᵥ state K B w' 0 (t+1)| := by
  let x := state K A w 0
  let z := A *ᵥ x t + K (path K A w 0 t)
  let r := outwardUnit (c ⬝ᵥ z)
  let b := r * outwardUnit (c k) * D
  let B := A.updateRow k (b • v)
  let w' := Function.update w t (r • outer c)
  have hB : fits (prior n D) B := by
    intro i
    by_cases h : i = k
    · subst i
      rw [show B k = b • v from updateRow_self]
      apply (norm_iff hD).mp
      rw [norm_smul,Real.norm_eq_abs]
      have he : |b| = D := by simp [b,r,abs_mul,abs_of_nonneg hD]
      rw [he]
      exact mul_le_of_le_one_right hD hv
    rw [show B i = A i from updateRow_ne h]
    exact ha i
  have hw' : legal w' := by
    intro j
    by_cases he : j = t
    · subst j; simpa [w',norm_smul,r] using outer_le c
    · simpa [w',he] using hw j
  have hs (j) (hj : j ≤ t) : path K B w' 0 j = path K A w 0 j := by
    apply path_preserved
    · intro l hl
      ext i
      change B i ⬝ᵥ x l = A i ⬝ᵥ x l
      by_cases h : i = k
      · subst i
        rw [show B k = b • v from updateRow_self,hk,smul_dotProduct,
          show v ⬝ᵥ x l = 0 from ho _ (by omega),smul_zero,zero_dotProduct]
      rw [show B i = A i from updateRow_ne h]
    exact fun i hi => Function.update_of_ne (by omega) _ _
  have he (j) (hj : j ≤ t) : state K B w' 0 j = x j := congrArg lastState (hs j hj)
  refine ⟨B,w',hB,hw',he,fun _ hi => updateRow_ne hi,?_⟩
  have heb : B *ᵥ x t = A *ᵥ x t + (b * (v ⬝ᵥ x t)) • axis k := by
    ext i
    change B i ⬝ᵥ x t = A i ⬝ᵥ x t + b * (v ⬝ᵥ x t) * axis k i
    by_cases h : i = k
    · subst i; simp [B,hk,axis,smul_dotProduct]
    · simp [B,h,axis]
  have hez : state K B w' 0 (t+1) =
      z + (b * (v ⬝ᵥ x t)) • axis k + r • outer c := by
    rw [state_succ,he t le_rfl,hs t le_rfl,heb,
      show w' t = r • outer c from Function.update_self ..]
    unfold z; abel
  have hn : 0 ≤ |c k| * D * (v ⬝ᵥ x t) + ∑ j, |c j| :=
    add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hD) hp)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [hez, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dot_axis,
    dot_outer,smul_eq_mul,smul_eq_mul]
  have hform : c ⬝ᵥ z + b * (v ⬝ᵥ x t) * c k + r * (∑ j, |c j|) =
      c ⬝ᵥ z + r * (|c k| * D * (v ⬝ᵥ x t) + ∑ j, |c j|) := by
    unfold b
    rw [← outward_mul (c k)]; ring
  rw [hform,show r = outwardUnit (c ⬝ᵥ z) from rfl,outward_add _ hn]
  exact le_add_of_nonneg_left (abs_nonneg _)

