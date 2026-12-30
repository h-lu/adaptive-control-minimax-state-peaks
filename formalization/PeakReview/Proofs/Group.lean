module

public import PeakReview.Proofs.Cost

/-! Grouped coordinates, including the coordinates outside the last full block. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Group

variable {k : ℕ} {D : ℝ} {w : Noise k} {B : Plant k}

def block (n : ℕ) (i : Fin k) := Finset.univ.filter (fun r : Fin n => r.val / (n/k) = i.val)

theorem block_card (hk : 1 ≤ k) (hn : k ≤ n) (i : Fin k) : (block n i).card = n/k := by
  let m := n/k
  have hm := Nat.div_pos hn hk
  have hl (j : Fin m) : m*i.val + j.val < n := calc
    _ < m*(i.val+1) := by rw [Nat.mul_succ];gcongr; exact j.isLt
    _ ≤ m*k := Nat.mul_le_mul_left _ i.isLt
    _ ≤ n := by rw [mul_comm];exact Nat.mul_div_le _ _
  let f (j : Fin m) : Fin n := ⟨_,hl j⟩
  have hi (j : Fin m) : f j ∈ block n i := by
    simp only [block,Finset.mem_filter,Finset.mem_univ,true_and,f]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt j.isLt,zero_add]
  change (block n i).card = m
  rw [←Fintype.card_fin m,←Finset.card_univ]
  symm
  apply Finset.card_bij (fun j _ => f j) (fun j _ => hi j)
  · intro j hj r hr e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  intro r hr
  have he : r.val/m = i.val := (Finset.mem_filter.mp hr).2
  refine ⟨⟨r.val%m,Nat.mod_lt _ hm⟩,Finset.mem_univ _,Fin.ext ?_⟩
  change m*i.val + r.val%m = r.val
  rw [←he,Nat.div_add_mod]

theorem mean_def (i : Fin k) (x : Vec n) :
    groupMean k x i = (∑ r ∈ block n i, x r) / (↑(n/k) : ℝ) := by
  simp only [groupMean,block,Finset.sum_filter]

@[simp] theorem mean_zero (n k : ℕ) : groupMean k (0 : Vec n) = 0 := by
  ext i; simp [mean_def]

theorem mean_add (k : ℕ) (x y : Vec n) : groupMean k (x+y) = groupMean k x + groupMean k y := by
  ext i; simp [mean_def, Finset.sum_add_distrib,add_div]

theorem mean_rep (hk : 1 ≤ k) (hn : k ≤ n) (x : Vec k) :
    groupMean k (replicateGroups n x) = x := by
  have hpos : (0 : ℝ) < ↑(n/k) := by exact_mod_cast Nat.div_pos hn hk
  ext i
  rw [mean_def]
  have he (r : Fin n) (hr : r ∈ block n i) : replicateGroups n x r = x i := by
    have e := (Finset.mem_filter.mp hr).2
    have hri : r.val / (n/k) < k := e.trans_lt i.isLt
    rw [replicateGroups,dite_eq_left hri]
    exact congrArg x (Fin.ext e)
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,block_card hk hn,
    mul_div_cancel_left₀ _ hpos.ne']

theorem mean_bound (hk : 1 ≤ k) (hn : k ≤ n) (x : Vec n) : ‖groupMean k x‖ ≤ ‖x‖ := by
  rw [norm_iff (norm_nonneg _)]
  intro i
  have hpos : (0 : ℝ) < ↑(n/k) := by exact_mod_cast Nat.div_pos hn hk
  rw [mean_def,abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => ‖x‖) fun _ _ => abs_coord _ _).trans
  rw [Finset.sum_const,nsmul_eq_mul,block_card hk hn,mul_comm]

theorem legal_rep (n : ℕ) (h : legal w) : legal (fun t => replicateGroups n (w t)) := by
  intro t
  rw [norm_iff zero_le_one]
  intro r
  simp only [replicateGroups]
  split
  · exact (abs_coord _ _).trans (h t)
  simp

theorem fits_rep (hk : 1 ≤ k) (hn : k ≤ n) (hD : 0 ≤ D)
    (ha : fits (prior k (↑(n/k)*D)) B) : fits (prior n D) (groupPlant n B) := by
  intro i j
  simp only [groupPlant,of_apply]
  split
  · have hpos : (0 : ℝ) < ↑(n/k) := by exact_mod_cast Nat.div_pos hn hk
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos,mul_comm D]
    exact ha _ _
  simpa using hD


theorem plant_mean (B : Plant k) (x : Vec n) :
    groupPlant n B *ᵥ x = replicateGroups n (B *ᵥ groupMean k x) := by
  ext r
  simp only [replicateGroups,mulVec,dotProduct,groupPlant,of_apply]
  by_cases hr : r.val / (n/k) < k
  · rw [dite_eq_left hr]
    simp only [groupMean]
    simp_rw [Finset.sum_div,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases hs : s.val / (n/k) < k
    · rw [dite_eq_left ⟨hr,hs⟩,Finset.sum_eq_single (⟨_,hs⟩ : Fin k)]
      · rw [ite_eq_left rfl];ring
      · intro j hj hne
        rw [ite_eq_right (fun e => hne (Fin.ext e.symm))]
        simp
      · simp
    · rw [dite_eq_right (fun h => hs h.2),zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right (fun e => hs (e.trans_lt j.isLt))]
      simp
  · simp [hr]

theorem rep_add (n : ℕ) (x y : Vec k) :
    replicateGroups n (x+y) = replicateGroups n x + replicateGroups n y := by
  ext r; simp only [replicateGroups,Pi.add_apply]; split <;> simp

def lift (K : Policy n) (h : List (Vec k)) :=
  (h.drop 1).foldl (fun l z => l ++ [K l + replicateGroups n (z - groupMean k (K l))]) [0]

def law (k : ℕ) (K : Policy n) : Policy k := fun h => groupMean k (K (lift K h))

theorem lift_snoc (K : Policy n) {h : List (Vec k)} (hl : 1 ≤ h.length) (z : Vec k) :
    lift K (h ++ [z]) =
      lift K h ++ [K (lift K h) + replicateGroups n (z - groupMean k (K (lift K h)))] := by
  unfold lift
  rw [List.drop_append_of_le_length hl,List.foldl_append]
  rfl


theorem commute (hk : 1 ≤ k) (hn : k ≤ n) (K : Policy n) (B : Plant k) (w : Noise k) (t : ℕ) :
    let h := path (law k K) B w 0 t
    let l := path K (groupPlant n B) (fun j => replicateGroups n (w j)) 0 t
    h = l.map (groupMean k) ∧ lift K h = l ∧ lastState h = groupMean k (lastState l) := by
  induction t with
  | zero =>
    exact ⟨by simp [path],rfl,(mean_zero n k).symm⟩
  | succ t ih =>
    let h := path (law k K) B w 0 t
    let l := path K (groupPlant n B) (fun j => replicateGroups n (w j)) 0 t
    let z := B *ᵥ lastState h + law k K h + w t
    let x := groupPlant n B *ᵥ lastState l + K l + replicateGroups n (w t)
    obtain ⟨he,hr,hx⟩ := ih
    have hu : law k K h = groupMean k (K l) := congrArg (fun a => groupMean k (K a)) hr
    have hv : z = groupMean k x := by
      unfold z x
      rw [plant_mean,mean_add,mean_add,mean_rep hk hn,mean_rep hk hn,hu]
      exact congrArg (fun a => B *ᵥ a + groupMean k (K l) + w t) hx
    change h ++ [z] = (l ++ [x]).map _ ∧ lift K (h ++ [z]) = l ++ [x] ∧
      lastState (h ++ [z]) = groupMean k (lastState (l ++ [x]))
    refine ⟨by rw [List.map_append,List.map_singleton,←hv];exact congrArg (· ++ [z]) he,
      ?_,by rwa [last_snoc,last_snoc]⟩
    rw [lift_snoc K (by simp [h]),show lift K h = l from hr]
    unfold z x
    rw [hu,plant_mean,show lastState h = _ from hx,
      show ∀ a b c : Vec k, a+b+c-b = a+c by intros;abel,rep_add]
    congr 2
    abel

end Group

theorem groupPolicy : Claim.groupPolicy := by
  intro n k hk hn D hD K
  refine ⟨Group.law k K,?_⟩
  intro B w hb hw A v
  refine ⟨Group.fits_rep hk hn hD hb,Group.legal_rep n hw,?_⟩
  intro t
  obtain ⟨h1,h2,h3⟩ := Group.commute hk hn K B w t
  exact ⟨h1,congrArg (fun h => groupMean k (K h)) h2,
    (congrArg norm h3).le.trans (Group.mean_bound hk hn _)⟩

theorem gamma_group (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) {D : ℝ} (hD : 0 ≤ D) :
    gamma k (↑(n/k)*D) ≤ gamma n D := by
  refine le_iInf fun K => ?_
  obtain ⟨L,hl⟩ := groupPolicy n k hk hn D hD K
  apply (allValue_le_cost L).trans
  apply allCost_le
  intro B hb w hw t
  obtain ⟨ha,hv,ht⟩ := hl B w hb hw
  exact (ENNReal.ofReal_le_ofReal (ht t).2.2).trans (state_le_allCost ha hv t)

