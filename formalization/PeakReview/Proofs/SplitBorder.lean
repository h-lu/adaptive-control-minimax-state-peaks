module

public import PeakReview.Proofs.Border
public import PeakReview.Proofs.CapTrack

/-! Adding and subtracting the witness row doubles the determinant while preserving all column caps. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Augment

open Cap

variable {D : ℝ} {M : Plant n} {d : Vec n} {z u : ℕ → Vec n} {k i j : ℕ}

def replacePair (M : Plant n) (i j : Fin n) :=
  (M.updateRow i (M i + M j)).updateRow j (M i - M j)

theorem replace_det (M : Plant n) (i j : Fin n) (h : i ≠ j) :
    (replacePair M i j).det = (-2:ℝ) * M.det := by
  let N := M.updateRow i (M i + M j)
  have hn : N.det = M.det := Matrix.det_updateRow_add_self M h
  have he : M i - M j = (-2:ℝ) • N j + N i := by
    unfold N
    rw [updateRow_self,updateRow_ne h.symm]
    module
  change (N.updateRow j _).det = _
  rw [he,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self,hn]
  have hz : (N.updateRow j (N i)).det = 0 :=
    Matrix.det_zero_of_row_eq h ((updateRow_ne h).trans updateRow_self.symm)
  rw [hz,add_zero]

theorem replace_bound {M : Plant n} (c : Vec n) (hc : ∀ j, 0 ≤ c j) (i j : Fin n) (h : i ≠ j)
    (hm : ∀ r, r ≠ i → r ≠ j → ∀ k, |M r k| ≤ c k)
    (hp : ∀ k, |M i k + M j k| ≤ c k) (hn : ∀ k, |M i k - M j k| ≤ c k) :
    2 * |M.det| ≤ (∏ k, c k) * H n := by
  have hb (r k) : |replacePair M i j r k| ≤ c k := by
    unfold replacePair
    by_cases he : r = j
    · subst r;rw [updateRow_self];exact hn k
    rw [updateRow_ne he]
    by_cases he' : r = i
    · subst r;rw [updateRow_self];exact hp k
    rw [updateRow_ne he']
    exact hm r he' he k
  have ht := det_caps _ c hc hb
  rw [replace_det M i j h,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  exact ht

theorem pair_border (hD : 0 ≤ D) {v z : Vec n} {l : Fin n}
    (hm : fits (prior n D) M) (hv : ‖v‖ ≤ 1)
    (hp : M l + d ∈ box n D) (hn : M l - d ∈ box n D)
    (hvp : |v l - d ⬝ᵥ z| ≤ 1) (hvn : |v l + d ⬝ᵥ z| ≤ 1) :
    |(bordered M v d z).det| ≤ H (n+1)/2 * D^n := by
  rw [bordered_eq]
  let c := join (fun _ : Fin n => D) (1:ℝ)
  have hc (j) : 0 ≤ c j := by cases j using Fin.lastCases <;> simp [c,hD]
  suffices hh : 2 * |(border M v d (-(d ⬝ᵥ z))).det| ≤ (∏ j, c j)*H (n+1) by
    simp only [c,Fin.prod_univ_castSucc,join_cast,join_last,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,mul_one] at hh
    linarith
  apply replace_bound c hc l.castSucc (Fin.last n) (Fin.castSucc_ne_last _)
  · intro r _ hr j
    cases r using Fin.lastCases with
    | last => contradiction
    | cast r =>
      cases j using Fin.lastCases with
      | last => simpa [c] using (abs_coord v r).trans hv
      | cast j => simpa [c] using hm r j
  · intro j
    cases j using Fin.lastCases with
    | last => simpa [c,sub_eq_add_neg] using hvp
    | cast j => simpa [c] using hp j
  · intro j
    cases j using Fin.lastCases with
    | last => simpa [c] using hvn
    | cast j => simpa [c] using hn j

theorem split_rows {F : Rows n} (hf : good D F) (hs : Split F d) :
    ∃ l, ∃ m ∈ F l, m+d ∈ F l ∧ m-d ∈ F l := by
  obtain ⟨l,f,hf',g,hg,r,hr,rfl⟩ := hs
  have hc := (hf l).2.2.1
  obtain ⟨hr,hu⟩ := hr
  refine ⟨l,(1/2:ℝ) • f + (1/2:ℝ) • g,
    hc hf' hg (by norm_num) (by norm_num) (by norm_num),?_,?_⟩
  · convert hc hf' hg (show 0 ≤ (1+r)/2 by linarith) (show 0 ≤ (1-r)/2 by linarith)
      (by ring) using 1
    module
  convert hc hf' hg (show 0 ≤ (1-r)/2 by linarith) (show 0 ≤ (1+r)/2 by linarith)
    (by ring) using 1
  module

