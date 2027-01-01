module
public import PeakReview.PlanarProof.ObservationFaces
public import PeakReview.Proofs.MixLong
public import PeakReview.Proofs.MixedLocal
public import PeakReview.Proofs.MixedEntry

/-! Reduction of a real counterexample. In four faces we first exclude
the analytic region, and select the first failed region condition.
This uses both closed children at each cut. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Observation
open Mesh Mesh.Dual Mesh.Dual.Directions Mesh.Normal Mesh.E4 Check

theorem first_failure {u : Dual.Point} {l : List Quad} (hf : ¬ Satisfies u l) :
    ∃ n : ℕ, n < l.length ∧ Satisfies u
      (l.take n ++ [Quad.line (0 • o)-l[n]?.getD (Quad.line o)]) := by
  induction l with
  | nil => exact (hf okNil).elim
  | cons p l ih =>
    by_cases hh : 0 ≤ p.val u
    · obtain ⟨n,hn,h⟩ := ih (fun he => hf (okCons.mpr ⟨hh,he⟩))
      refine ⟨n+1,Nat.succ_lt_succ hn,?_⟩
      simp only [List.take_succ_cons,List.cons_append,List.getElem?_cons_succ,okCons]
      exact ⟨hh,h⟩
    refine ⟨0,Nat.succ_pos _,?_⟩
    change Satisfies u [Quad.line (0 • o)-p]
    apply okCons.mpr
    refine ⟨?_,okNil⟩
    rw [q_sub,Quad.val,l_smul,Nat.cast_zero,zero_mul]
    exact sub_nonneg.mpr (le_of_not_ge hh)

variable {i : Fin 12} {p : Mix} {c : ℝ} {sg : Bool}

theorem Choice.rows_ok (e : Choice i p c sg) {j : ℕ}
    (hs : Satisfies (vec i p c) (faces (situation i p) sg j)) :
    Satisfies (vec i p c) (kernelRows (situation i p) sg j) := by
  obtain ⟨pz,pv,cz,cv,hd,he⟩ := e.projections
  simp only [kernelRows,okMore,okCons,okNil,and_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e.obj,e.ratios⟩,e.inputs_ok⟩,e.costs_ok⟩,e.param_ok⟩,
    pz⟩,pv⟩,cz⟩,cv⟩,hd⟩,he⟩,e.cross_ok⟩,e.limits_ok.1⟩,
    e.limits_ok.2⟩,e.directed.1⟩,e.directed.2⟩,e.choose_ok⟩,hs⟩

theorem Choice.outside (e : Choice i p c sg) : ¬ Satisfies (vec i p c) regionRows := by
  intro hh
  apply e.bad
  apply Corner.region_ok e.domain
  have hz := e.zUnit
  have hu := hz.snd
  simp only [regionRows,okCons,okNil,and_true,q_sub,q_smul,Quad.val,l_sub,l_smul,
    Nat.cast_ofNat,a,b,Z,v₁,w₁,z,h,o,Lin.val,Nat.reduceMod,vec] at hh
  obtain ⟨ha,hb,hv,hw,ht,hl,hr,hm⟩ := hh
  constructor
  · linarith only [ha]
  · linarith only [hb]
  · apply le_of_mul_le_mul_left _ hz.pos
    linarith only [hv]
  · apply le_of_mul_le_mul_left _ hz.pos
    linarith only [hw]
  · apply le_of_mul_le_mul_left _ hz.pos
    linarith only [ht]
  · apply le_of_mul_le_mul_left _ hz.pos
    linarith only [hl,hu]
  · apply le_of_mul_le_mul_left _ hz.pos
    linarith only [hr,hu]
  · apply le_of_mul_le_mul_left _ hz.pos
    rw [← hu] at hm
    unfold rayZ at hm
    linarith only [hm]

theorem Choice.reject (e : Choice i p c sg) (hc : Covered i) : False := by
  obtain ⟨k,hk⟩ := specified_case i p
  have hs : possibleCase (frame i.val k.val) := by
    rw [hk]
    exact possible_pair (rayV p) (rayZ p) (posBit i.val 0 == posBit i.val 1)
  obtain ⟨j,hj,hh⟩ := e.active
  have hg := hc k hs sg j hj
  rw [hk] at hg
  have ht : Proper (vec i p c) := by
    apply (e.fits 0 8).proper rfl
    intro k hk
    unfold vec
    split <;> first | rfl | omega
  split at hg
  · obtain ⟨n,hn,hf⟩ := first_failure e.outside
    change n < 8 at hn
    apply (hg ⟨n,hn⟩).reject ht (e.fits j.val n) (max_hi _ _ _ _)
    simp only [sheet,ite_eq_left hn]
    rw [okMore]
    exact ⟨e.rows_ok hh,hf⟩
  apply hg.reject ht (e.fits j.val 8) (max_hi _ _ _ _)
  simp only [sheet,show ¬ (8:ℕ)<8 by decide,ite_false,List.append_nil]
  exact e.rows_ok hh

theorem mixed_of_covers (covers : ∀ i : Fin 12, i.val/4 < 2 → Covered i) : Claim.mixed := by
  intro d p hp
  obtain ⟨i,hi,hs,hv⟩ := mixEntry d p hp
  by_contra hn
  by_cases hd : i.val / 4 < 2
  · have e : Event i p := ⟨hi.symm ▸ hp,hd,hs,hn⟩
    obtain ⟨c,sg,h⟩ := e.select
    exact h.reject (covers i hd)
  have hb : mixBad i p (mixRoot i) := ⟨covered_self hv,hv,hs,hi.symm ▸ hp,hn⟩
  exact treeSound _ _ _ (mixLocal i p).2 120 _ (GridCalc.mixLong i (by omega)) hb

end StatePeaks.Proof.PlanarProof.Observation
