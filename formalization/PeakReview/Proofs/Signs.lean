module

public import PeakReview.Proofs.Cube

/-! Sign attainment, divisibility and doubling at consecutive orders. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem signDet : Claim.signDet := by
  intro k hk A ha
  cases k with
  | zero => omega
  | succ n =>
    let c : Vec (n+1) := fun i => if i = 0 then 0 else -1
    let v : Vec (n+1) := fun i => if i = 0 then 1 else 2
    have hi (i j : Fin (n+1)) : ∃ b : ℤ, v i * b = A i j + c i * A 0 j := by
      by_cases h : i = 0
      · subst i
        rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (ha 0 j) with he|he
        · exact ⟨1,by simp [v,c,he]⟩
        · exact ⟨-1,by simp [v,c,he]⟩
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (ha i j) with he|he <;>
        rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (ha 0 j) with he'|he'
      · exact ⟨0,by norm_num [v,c,h,he,he']⟩
      · exact ⟨1,by norm_num [v,c,h,he,he']⟩
      · exact ⟨-1,by norm_num [v,c,h,he,he']⟩
      · exact ⟨0,by norm_num [v,c,h,he,he']⟩
    choose b hb using hi
    let B := Matrix.of b
    let C := B.map (fun z : ℤ => (z : ℝ))
    have hdet : (Matrix.of fun i j => v i * C i j).det = A.det :=
      Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) hb
    have hp : ∏ i, v i = 2^n := by simp [Fin.prod_univ_succ,v]
    refine ⟨B.det,?_⟩
    rw [←hdet,Matrix.det_mul_column,hp,Int.cast_det,Nat.add_sub_cancel]

theorem sign_row (A : Plant (n+1)) (h : fits (prior _ 1) A) (i : Fin (n+1)) :
    ∃ v : Vec (n+1), (∀ j, |v j| = 1) ∧ |A.det| ≤ |(A.updateRow i v).det| := by
  let c := fun j : Fin (n+1) =>
    (-1 : ℝ)^(i.val+j.val) * (A.submatrix i.succAbove j.succAbove).det
  let v := fun j => outwardUnit (c j)
  refine ⟨v,fun j => outward_abs _,?_⟩
  have hm (j : Fin (n+1)) :
      (A.updateRow i v).submatrix i.succAbove j.succAbove =
      A.submatrix i.succAbove j.succAbove := by
    ext a b; simp [i.succAbove_ne a]
  have he : (A.updateRow i v).det = ∑ j, |c j| := by
    rw [det_succ_row _ i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hm,updateRow_self, ← outward_mul]
    unfold c v
    ring
  rw [he,det_succ_row A i]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (le_abs_self _)
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [mul_comm _ (A i j),mul_assoc,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h i j)

theorem signed_max (n : ℕ) : ∃ A : Plant n, (∀ i j, |A i j| = 1) ∧ |A.det| = H n := by
  cases n with
  | zero =>
    exact ⟨1,fun i => Fin.elim0 i,by simp⟩
  | succ n =>
    have step (s : Finset (Fin (n+1))) :
        ∃ A : Plant (n+1), fits (prior _ 1) A ∧ (∀ i ∈ s, ∀ j, |A i j| = 1) ∧ |A.det| = H (n+1) := by
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨A,hA,e⟩ := det_attained (n+1)
        exact ⟨A,hA,by simp,e.symm⟩
      | insert i s hi ih =>
        obtain ⟨A,hA,h,e⟩ := ih
        obtain ⟨v,hv,he⟩ := sign_row A hA i
        have hk : fits (prior _ 1) (A.updateRow i v) := by
          intro r j
          by_cases hr : r = i
          · simpa [hr] using (hv j).le
          rw [updateRow_ne hr]
          exact hA _ _
        refine ⟨_,hk,?_,le_antisymm (cube_det _ hk) (e.ge.trans he)⟩
        intro r hr j
        rcases Finset.mem_insert.mp hr with rfl | hr
        · simpa using hv j
        rw [updateRow_ne (fun e : r = i => hi (e ▸ hr))]
        exact h _ hr _
    obtain ⟨A,_,h,e⟩ := step Finset.univ
    exact ⟨A,fun i => h i (Finset.mem_univ i),e⟩

theorem H_double (hn : 1 ≤ n) : 2 * H n ≤ H (n+1) := by
  let j : Fin n := ⟨0,hn⟩
  obtain ⟨A,hA,e⟩ := det_attained n
  let M : Plant (n+1) := Matrix.of (Fin.cons (Fin.cons 1 (A j))
    (fun i => Fin.cons (if i = j then -1 else 0) (A i)))
  have hM : fits (prior _ 1) M := by
    intro r s
    cases r using Fin.cases <;> cases s using Fin.cases <;> simp [M]
    · exact hA _ _
    · split <;> norm_num
    · exact hA _ _
  let N := M.updateRow 0 (M 0 + (-1 : ℝ) • M j.succ)
  have he : N.det = M.det := det_updateRow_add_smul_self M (Fin.succ_ne_zero j).symm _
  have hsub : N.submatrix Fin.succ (Fin.succAbove 0) = A := by
    ext i s; simp [N,M]
  have hdet : N.det = 2 * A.det := by
    rw [det_succ_row_zero,Fin.sum_univ_succ,hsub]
    norm_num [N,M]
  have hu := cube_det M hM
  rw [←he,hdet,abs_mul,←e,abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
  exact hu

