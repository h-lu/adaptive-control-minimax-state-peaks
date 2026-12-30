module

public import PeakReview.Proofs.Observation

/-! Recovery at all cuts by moving the observation and candidate rows together. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

open Metric
variable {D : ℝ} {F G : Rows n} {Fs : ℕ → Rows n} {xs ys : ℕ → Vec n} {x y : Vec n}

/-- A uniform evaluation error, valid for every nearest-point choice in this row. -/
def dotErr (D : ℝ) (x x' : Vec n) (S S' : Set (Vec n)) : ℝ :=
  n * hausdorffDist S' S * ‖x‖ + n * D * dist x' x

theorem dotErr_nonneg (hD : 0 ≤ D) (x x' : Vec n) (S S' : Set (Vec n)) :
    0 ≤ dotErr D x x' S S' := by
  have := hausdorffDist_nonneg (s := S') (t := S)
  unfold dotErr
  positivity

theorem dotErr_bound {a a' x' : Vec n} {S S' : Set (Vec n)} (h : a' ∈ box n D)
    (hD : 0 ≤ D) (he : dist a' a ≤ hausdorffDist S' S) :
    |a' ⬝ᵥ x' - a ⬝ᵥ x| ≤ dotErr D x x' S S' := by
  rw [show a' ⬝ᵥ x' - a ⬝ᵥ x = (a'-a) ⬝ᵥ x + a' ⬝ᵥ (x'-x) by
    rw [sub_dotProduct, dotProduct_sub]; ring]
  have hb := (norm_iff hD).mpr h
  unfold dotErr
  rw [dist_eq_norm]
  rw [dist_eq_norm] at he
  exact (abs_add_le _ _).trans (add_le_add ((dot_bound _ _).trans (by gcongr))
    ((dot_bound _ _).trans (by gcongr)))

/-- The residual is contracted by 1/(1+error). The same response works for
every point of the old cut, including a whole exposed face. -/
theorem recover_points (hD : 0 ≤ D) (hf : good D F) (hs : ∀ j, good D (Fs j))
    (hr : rowLimit Fs F) (hx : Tendsto xs atTop (𝓝 x)) (hy : y ∈ observations F x) :
    ∃ ys : ℕ → Vec n, Tendsto ys atTop (𝓝 y) ∧ (∀ j, ys j ∈ observations (Fs j) (xs j)) ∧
      ∀ i, ∀ a ∈ update F x y i, ∃ as' : ℕ → Vec n, Tendsto as' atTop (𝓝 a) ∧
        ∀ j, as' j ∈ update (Fs j) (xs j) (ys j) i := by
  choose b hb using (pop_of_good hf)
  choose bs hbs hbt using fun i => row_approx hf hs hr i (hb i)
  let err := fun i j => dotErr D x (xs j) (F i) (Fs j i)
  let c := fun i j => (1 + err i j)⁻¹
  have ep (i j) : 0 ≤ err i j := dotErr_nonneg hD _ _ _ _
  have cp (i j) : 0 < c i j := inv_pos.mpr (by linarith [ep i j])
  have cl (i j) : 0 ≤ 1 - c i j := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by linarith [ep i j]))
  have ct (i) : Tendsto (c i) atTop (𝓝 1) := by
    have et : Tendsto (err i) atTop (𝓝 0) := by
      simpa [err,dotErr] using (((hr i).const_mul (n:ℝ)).mul_const ‖x‖).add
        ((tendsto_iff_dist_tendsto_zero.mp hx).const_mul (n*D))
    simpa [c] using (et.const_add 1).inv₀ (by norm_num)
  let Y : ℕ → Vec n := fun j i => c i j * y i + (1-c i j) * (bs i j ⬝ᵥ xs j)
  have yt : Tendsto Y atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [Y] using ((ct i).mul_const (y i)).add
      ((tendsto_const_nhds.sub (ct i) (a := 1)).mul (dot_limit (hbt i) hx))
  have recov : ∀ i, ∀ a ∈ update F x y i, ∃ as' : ℕ → Vec n, Tendsto as' atTop (𝓝 a) ∧
      ∀ j, as' j ∈ update (Fs j) (xs j) (Y j) i := by
    intro i a ha
    choose as' has he using fun j =>
      row_nearest (hf i).2.1 (hs j i).2.1 (hs j i).1 ha.1
    have ht : Tendsto as' atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hr i)
        (fun _ => dist_nonneg) he)
    refine ⟨fun j => c i j • as' j + (1-c i j) • bs i j, ?_, ?_⟩
    · simpa using ((ct i).smul ht).add
        ((tendsto_const_nhds.sub (ct i) (a := 1)).smul (hbt i))
    intro j
    refine ⟨(hs j i).2.2.1 (has j) (hbs i j) (cp i j).le (cl i j) (by ring),?_⟩
    have h1 : |as' j ⬝ᵥ xs j - y i| ≤ 1 + err i j := by
      rw [show as' j ⬝ᵥ xs j - y i =
        (a ⬝ᵥ x - y i) + (as' j ⬝ᵥ xs j - a ⬝ᵥ x) by ring]
      exact (abs_add_le _ _).trans (add_le_add ha.2
        (dotErr_bound ((hs j i).2.2.2 (has j)) hD (he j)))
    dsimp only [Y]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos (cp i j)]
    exact (mul_le_mul_of_nonneg_left h1 (cp i j).le).trans_eq
      (inv_mul_cancel₀ (by linarith [ep i j]))
  refine ⟨Y,yt,?_,recov⟩
  intro j i
  obtain ⟨a,ha⟩ := (show populated (update F x y) from hy) i
  obtain ⟨a',_,ha'⟩ := recov i a ha
  exact ⟨a' j,ha' j⟩

theorem lower_cut (hD : 0 ≤ D) (hf : good D F) (hs : ∀ j, good D (Fs j))
    (hr : rowLimit Fs F) (hx : Tendsto xs atTop (𝓝 x)) (hy : y ∈ observations F x) :
    ∃ ys : ℕ → Vec n, Tendsto ys atTop (𝓝 y) ∧ (∀ j, ys j ∈ observations (Fs j) (xs j)) ∧
      rowLimit (fun j => update (Fs j) (xs j) (ys j)) (update F x y) := by
  obtain ⟨ys,yt,hm,hp⟩ := recover_points hD hf hs hr hx hy
  refine ⟨ys,yt,hm,?_⟩
  intro i
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ,G,hψ,hg,hG⟩ := rows_subseq hD (Fs := fun j => update
    (Fs (φ j)) (xs (φ j)) (ys (φ j))) (fun j => update_good (hs _) (hm _))
  have ht := hφ.comp hψ.tendsto_atTop
  have hi := update_limit_subset hf (fun j => hs (φ (ψ j))) (rows_comp hr ht)
    (hx.comp ht) (yt.comp ht) (fun _ => hm _) hG hg
  have he : G = update F x y := by
    funext l
    refine Set.Subset.antisymm (hi l) ?_
    intro a ha
    obtain ⟨a',ha',hmem⟩ := hp l a ha
    exact row_mem hG (fun j => update_good (hs (φ (ψ j))) (hm _)) hg l
      (ha'.comp ht) (fun j => hmem _)
  subst G
  exact ⟨ψ, hg i⟩

theorem slabLimits : Claim.slabLimits := by
  intro n _ D hD F x Fs xs hf hs hr hx
  exact ⟨fun _ hm => upper_cut hD hf hs hr hx hm, fun _ hy => lower_cut hD hf hs hr hx hy⟩

