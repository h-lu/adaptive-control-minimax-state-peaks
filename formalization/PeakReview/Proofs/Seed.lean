module

public import PeakReview.Proofs.Assign

/-! Two outward transitions and the second coefficient in (1.8). -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Attack
variable {D : ℝ} {K : Policy n} {t : ℕ}

theorem one_coord (x : Vec n) (k : Fin n) : |x k| ≤ ∑ j, |x j| :=
  Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

theorem two_coords (x : Vec n) {k e : Fin n} (h : e ≠ k) :
    |x k| + |x e| ≤ ∑ j, |x j| := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  exact add_le_add le_rfl (Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_erase.mpr ⟨h,Finset.mem_univ e⟩))

theorem seed_arith (hD : 0 ≤ D) (x : Vec n) (hx : ∀ i, 1 ≤ |x i|)
    {e : Fin n} (he : |x e| = ‖x‖) :
    ‖x‖ * (n*D + lowerExtra D) ≤ ‖x‖ * D * (outer x ⬝ᵥ x) + (‖x‖ + 1) := by
  have hp : 1 ≤ ‖x‖ := (hx _).trans_eq he
  have hsum : (n:ℝ) - 1 ≤ ∑ j ∈ Finset.univ.erase e, |x j| := by
    have hs := Finset.sum_le_sum (s := Finset.univ.erase e) (fun j _ => hx j)
    have hn : 1 ≤ n := by have := e.isLt; omega
    simpa [Finset.card_erase_of_mem, Nat.cast_sub hn] using hs
  rw [dotProduct_comm, dot_outer, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), he]
  let s := ∑ j ∈ Finset.univ.erase e, |x j|
  have hbase : ‖x‖*D*((n:ℝ)+(‖x‖-1)) ≤ ‖x‖ * D * (‖x‖ + s) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold s; linarith
  unfold lowerExtra
  split
  · rename_i hd
    have hpos : 1 ≤ ‖x‖*D := one_le_mul_of_one_le_of_one_le hp hd
    have := mul_le_mul_of_nonneg_right hpos (sub_nonneg.mpr hp)
    unfold s at hbase
    linarith
  · unfold s at hbase
    linarith [mul_nonneg (mul_nonneg (norm_nonneg x) hD) (sub_nonneg.mpr hp)]

def rate (n : ℕ) (D : ℝ) (t : ℕ) := (n*D + lowerExtra D)*D^(t-1)

/-- The coordinate e is reserved for the final transition. The remaining assigned
rows lie in the selected minor. It need not maximize the restricted family. -/
def Stage (K : Policy n) (D : ℝ) (t : ℕ) : Prop :=
  ∃ (A : Plant n) (w : Noise n) (e : Fin n) (s : Fin (t+1) → Fin n),
    fits (prior n D) A ∧ legal w ∧ A e = 0 ∧ e ∈ Set.range s ∧
    (∀ i, i ∉ Set.range s → A i = 0) ∧
    let x := state K A w 0
    0 < largest x t ∧ 0 < |minor x s| ∧ largest x t * rate n D t ≤ |minor x s|

theorem grow_det {x x' : ℕ → Vec n} (s : Fin t → Fin n) (k : Fin n)
    (hk : ∀ i, s i ≠ k) (h : ∀ j ≤ t, x' j = x j)
    (v : Vec n) (hb : let c := gradient x (Fin.cons k s)
      |c k| * D * (v ⬝ᵥ x t) + (∑ j, |c j|) ≤ |c ⬝ᵥ x' (t+1)|) :
    |minor x s| * D * (v ⬝ᵥ x t) + (∑ j, |gradient x (Fin.cons k s) j|) ≤
      |minor x' (Fin.cons k s)| := by
  dsimp only at hb
  rw [grad_new x s k hk] at hb
  rw [←grad_current,grad_congr h]
  exact hb

theorem seed (hn : 2 ≤ n) (hD : 0 ≤ D) (K : Policy n) : Stage K D 1 := by
  let w : Noise n := fun _ => outer (K [0])
  have hw : legal w := fun _ => outer_le _
  let x := state K 0 w 0
  have hx (j : Fin n) : 1 ≤ |x 1 j| := by
    dsimp only [x]
    rw [first_step,show w 0 = outer (K [0]) from rfl,outer_add]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hn' : 1 ≤ n := by omega
  obtain ⟨e,he⟩ := norm_attained hn' (x 1)
  let s := fun _ : Fin 1 => e
  obtain ⟨k,hk⟩ := outside (r := s) hn
  have hne : e ≠ k := hk 0
  let c := gradient x (Fin.cons k s)
  let v := outer (x 1)
  have ho : ∀ j < 1, v ⬝ᵥ x j = 0 := by
    intro j hj
    rw [show j = 0 by omega]
    simp [x]
  have hp : 0 ≤ v ⬝ᵥ x 1 := by
    dsimp [v]; rw [dotProduct_comm,dot_outer]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨B,w',hB,hw',hs,hkeep,hb⟩ :=
    assign (K := K) (k := k) hD (fits_zero _ hD) hw rfl v c (outer_le _) ho hp
  let x' := state K B w' 0
  refine ⟨B,w',e,Fin.cons k s,hB,hw',hkeep e hne,⟨(0 : Fin 1).succ,by simp [s]⟩,?_,?_⟩
  · intro i hi
    apply hkeep
    exact fun h => hi ⟨0, by simp [h]⟩
  have hg := grow_det (x := x) (x' := x') (D := D) s k hk hs v hb
  have hm : |minor x s| = ‖x 1‖ := by rw [minor,Matrix.det_fin_one]; exact he
  have hsum : ‖x 1‖ + 1 ≤ ∑ j, |c j| := by
    have hc : c k = minor x s := grad_new x s k hk
    have hc' : c e = -x 1 k := grad_old x e k hne
    apply le_trans _ (two_coords c hne)
    rw [hc,hc',abs_neg,hm]
    exact add_le_add le_rfl (hx k)
  have hp' : 1 ≤ ‖x 1‖ := (hx e).trans_eq he
  rw [hm] at hg
  have hle := (add_le_add le_rfl hsum).trans hg
  have hmax : largest x' 1 = ‖x 1‖ :=
    (largest_congr hs).trans (largest_one x hn')
  change 0 < largest x' 1 ∧ 0 < |minor x' (Fin.cons k s)| ∧ _
  rw [hmax]
  refine ⟨by linarith,lt_of_lt_of_le ?_ hle,?_⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hp) (by positivity)
  · rw [rate, Nat.sub_self, pow_zero, mul_one]
    exact (seed_arith hD _ hx he).trans hle

