module

public import PeakReview.Proofs.Phase

/-! Physical feasibility of the retained signed segment, even after an artificial first transition. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Replay

structure Valid (D : ℝ) (K : Policy n) (A : Plant n) (x : Vec n) (m : LocalPlay n) : Prop where
  signs : ∀ i, |m.signs i| = 1
  head : m.xs.head? = some 0
  last : lastState m.xs = signed m.signs x
  cmd : m.u = localLaw D K m.switchTime m.xs
  rows : m.F = rowsAt (prior n D) (localLaw D K m.switchTime) m.xs
  fit : fits m.F (conjugate m.signs A)
  test : phase D K m.xs m.crossed m.switchTime

variable {D : ℝ} {K : Policy n} {x v : Vec n} {A : Plant n} {m : LocalPlay n}

theorem Valid.ne (h : Valid D K A x m) : m.xs ≠ [] := by
  have := h.head
  rintro he
  rw [he] at this
  contradiction

theorem Valid.real (h : Valid D K A x m) :
    ∃ w : Noise n, legal w ∧ path (localLaw D K m.switchTime)
      (conjugate m.signs A) w 0 (m.xs.length-1) = m.xs := by
  have ha := h.fit
  rw [h.rows] at ha
  obtain ⟨_,w,hw,he,_⟩ := fits_replay h.head ha
  exact ⟨w,hw,he⟩

theorem reset_valid (ha : fits (prior n D) A) (hu : ‖K [0]‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    let σ := fun i => StatePeaks.sign (K [0] i) * StatePeaks.sign (v i)
    let z := signed σ v
    Valid D K A v ⟨σ,[0,z],update (prior n D) 0 (z-K [0]),K [0,z],false,none⟩ := by
  intro σ z
  have hs (i) : |σ i| = 1 := by simp [σ,abs_mul,sign_abs]
  refine ⟨hs,rfl,rfl,?_,?_,?_,?_⟩
  · simp only [localLaw, scaled_eq (.inl hu)]
  · change update _ _ _ = rowsAt _ (localLaw D K none) ([0] ++ [z])
    rw [rows_snoc _ _ (by simp),rows_singleton,last_singleton,localLaw,scaled_eq (.inl hu)]
  · rw [fits_update]
    exact ⟨signed_fits hs ha, by rw [mulVec_zero, sub_zero]; exact restart_legal hu hv⟩
  · exact ⟨le_rfl, fun h => (h.not_ge hu).elim⟩

theorem step_fit (h : Valid D K A x m) {e : Vec n} (he : ‖e‖ ≤ 1)
    (hv : v = A *ᵥ x + signed m.signs m.u + e) :
    fits (update m.F (lastState m.xs) (signed m.signs v - m.u)) (conjugate m.signs A) := by
  rw [fits_update, h.last, hv, signed_add, signed_add, signed_mul h.signs,
    signed_invol h.signs]
  refine ⟨h.fit,?_⟩
  rw [show ∀ a u b : Vec n, a + u + b - u - a = b by intros; abel, signed_norm h.signs]
  exact he

theorem no_restart_cross (hD : 0 < D) (h : Valid D K A x m)
    (hr : ¬(m.crossed = false ∧ ‖K [0]‖ ≤ 1 ∧ ‖v‖ < factor n / D))
    (hf : fits (update m.F (lastState m.xs) (signed m.signs v - m.u)) (conjugate m.signs A))
    (hc : m.crossed = false) (hs : m.switchTime = none) : factor n / D ≤ ‖v‖ := by
  rcases le_or_gt ‖K [0]‖ 1 with hu|hu
  · exact le_of_not_gt fun hv => hr ⟨hc,hu,hv⟩
  have hp := h.test
  rw [hc,hs] at hp
  have hl := (show m.xs.length ≤ 2 ∧ (1 < ‖K [0]‖ → m.xs = [0]) from hp).2 hu
  have he := (fits_update.mp hf).2
  rw [hl,last_singleton,mulVec_zero,sub_zero] at he
  have hmu := h.cmd
  rw [hs,localLaw,hl] at hmu
  have hb := norm_sub_le (signed m.signs v) (signed m.signs v - m.u)
  rw [sub_sub_cancel,signed_norm h.signs] at hb
  have ha := scaled_cross hD hu
  rw [←hmu] at ha
  linarith

theorem advance (hD : 0 < D) (h : Valid D K A x m)
    (hr : ¬(m.crossed = false ∧ ‖K [0]‖ ≤ 1 ∧ ‖v‖ < factor n / D))
    (hf : fits (update m.F (lastState m.xs) (signed m.signs v - m.u)) (conjugate m.signs A)) :
    Valid D K A v (localStep D K m v) := by
  let z := signed m.signs v
  let st := nextStop D m.xs z m.crossed m.switchTime
  let L := localLaw D K st
  let G := update m.F (lastState m.xs) (z-m.u)
  have he : G = rowsAt (prior n D) L (m.xs ++ [z]) := by
    rw [rows_snoc L _ h.ne]
    have hk : L m.xs = m.u :=
      (law_keeps D K m.xs z m.crossed m.switchTime _ h.ne le_rfl).trans h.cmd.symm
    have hp : past L m.xs = past (localLaw D K m.switchTime) m.xs :=
      past_congr (fun l hl ht => law_keeps D K m.xs z m.crossed m.switchTime _ hl ht.le)
    unfold G
    rw [hk,h.rows]
    unfold rowsAt
    rw [hp]
  have hl : L (m.xs ++ [z]) = if st.isSome then onRows G predict z else scaled D K (m.xs ++ [z]) := by
    rw [he]
    exact law_after D K m.xs z m.crossed m.switchTime h.test
  have ht := phase_step (z := z) h.test h.ne (by
    rw [show ‖z‖ = ‖v‖ from signed_norm h.signs _]
    exact no_restart_cross hD h hr hf)
  rw [show ‖z‖ = ‖v‖ from signed_norm h.signs _] at ht
  unfold localStep
  dsimp only
  rw [ite_eq_right hr]
  exact ⟨h.signs,(List.head?_append_of_ne_nil _ h.ne).trans h.head,last_snoc _ _,hl.symm,he,hf,ht⟩

theorem local_valid (hD : 0 < D) (hτ : factor n / D ≤ 1)
    (K : Policy n) (ha : fits (prior n D) A) {w : Noise n} (hw : legal w) (t : ℕ) :
    let h := path (extend D K) A w 0 t
    Valid D K A (lastState h) (localPlay D K h) := by
  induction t with
  | zero =>
    have hs (i : Fin n) : |(fun _ : Fin n => (1:ℝ)) i| = 1 := abs_one
    refine ⟨hs,rfl,?_,rfl,?_,signed_fits hs ha,?_⟩
    · change (0 : Vec n) = signed (fun _ => 1) 0
      ext; simp [signed]
    · exact (rows_singleton (scaled D K) 0 (prior n D)).symm
    · exact ⟨show 1 ≤ 2 by decide,fun _ => rfl⟩
  | succ t ih =>
    let l := path (extend D K) A w 0 t
    let m := localPlay D K l
    let v := state (extend D K) A w 0 (t+1)
    have h : Valid D K A (lastState l) m := ih
    have he : localPlay D K (l ++ [v]) = localStep D K m v := by
      unfold localPlay
      rw [List.drop_append_of_le_length (by simp [l]), List.foldl_append]
      rfl
    dsimp only
    rw [path_succ, last_snoc, he]
    by_cases hr : m.crossed = false ∧ ‖K [0]‖ ≤ 1 ∧ ‖v‖ < factor n / D
    · change Valid D K A v (localStep D K m v)
      unfold localStep
      dsimp only
      rw [ite_eq_left hr]
      exact reset_valid ha hr.2.1 (hr.2.2.le.trans hτ)
    exact advance hD h hr (step_fit h (hw t) (state_succ _ _ _ _ _))

end Replay

theorem segmentReplay : Claim.segmentReplay := by
  intro n _ D hD hτ K A w ha hw t l m L B
  have h : Replay.Valid D K A (lastState l) m := Replay.local_valid hD hτ K ha hw t
  refine ⟨h.signs,h.last,h.cmd,h.rows,h.fit,h.real,?_⟩
  intro s hs
  have ht := h.test
  rw [hs] at ht
  obtain ⟨hsl,hr,j,_,hj,he,_⟩ := ht
  exact ⟨hsl,⟨j,hj,he⟩,hr⟩

