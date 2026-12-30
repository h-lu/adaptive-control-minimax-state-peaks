module

public import PeakReview.Proofs.ForceFrame

/-! The final adversarial move from separation of projections, with the full signed noise gain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower

variable {D R q r : ℝ} {F G : Rows n} {x u : Vec n} {t : ℕ}

def mass (v : Vec n) := ∑ j, |v j|

theorem mass_one (x : Vec n) (h : ‖x‖ = 1) (hn : 1 ≤ n) : 1 ≤ mass x := by
  obtain ⟨i,hi⟩ := norm_attained hn x
  exact (hi.trans h).symm.le.trans (Attack.one_coord x i)

def fiber (S : Set (Vec n)) (x : Vec n) (a : ℝ) := {p ∈ S | p ⬝ᵥ x = a}

def retained (F : Rows n) (x d y : Vec n) :=
  (∀ i, (fiber (F i) x (y i)).Nonempty) ∧
    ∃ i, d ∈ halfDiff (fiber (F i) x (y i))

theorem retain_step {y d : Vec n} (h : retained F x d y) (hr : 0 ≤ r) (u : Vec n)
    (hle : R ≤ |d ⬝ᵥ (y+u)| + r * mass d) :
    ∃ z, separated R (cut F x (z-u) r) z := by
  let s := outwardUnit (d ⬝ᵥ (y+u))
  let w := (s*r) • outer d
  let z := y+u+w
  have hsub (i : Fin n) : fiber (F i) x (y i) ⊆ cut F x (z-u) r i := by
    rintro p ⟨hp,he⟩
    refine ⟨hp,?_⟩
    rw [he,show z-u=y+w by unfold z;abel,Pi.add_apply,sub_add_cancel_left,abs_neg]
    simp [w,s,outer,abs_mul,abs_of_nonneg hr]
  obtain ⟨hp,i,hi⟩ := h
  refine ⟨z,fun j => (hp j).mono (hsub j),i,d,half_mono (hsub i) hi,?_⟩
  have hd : 0 ≤ mass d := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [show z = y+u+(s*r) • outer d from rfl,dotProduct_add,dotProduct_smul,dot_outer,
    smul_eq_mul,mul_assoc,show ∑ j, |d j| = mass d from rfl,outward_add _ (mul_nonneg hr hd)]
  exact hle

theorem last_two {d y z : Vec n} (hr : 0 ≤ r) (hy : retained F x d y)
    (hz : retained F x d z)
    (he : R ≤ |d ⬝ᵥ (y-z)|/2 + r * mass d) :
    force q R 1 r F x := by
  intro u
  have h : 2*(R-r*mass d) ≤ |d ⬝ᵥ (y+u) - d ⬝ᵥ (z+u)| := by
    rw [dotProduct_add,dotProduct_add,add_sub_add_right_eq_sub,←dotProduct_sub]
    linarith
  exact (two_cases h).elim (fun h => retain_step hy hr u (by linarith))
    (fun h => retain_step hz hr u (by linarith))

theorem orient_two (d : ℝ) {p : Vec n} {S : Set (Vec n)} (hp : p ∈ halfDiff S)
    (x : Vec n) :
    ∃ a b : ℝ, (fiber S x a).Nonempty ∧ (fiber S x b).Nonempty ∧
      d * (a-b) = 2 * |d| * |p ⬝ᵥ x| := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hp
  rw [smul_dotProduct,smul_eq_mul,sub_dotProduct,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have he : 2 * |d| * (1/2 * |u ⬝ᵥ x - v ⬝ᵥ x|) = |d * (u ⬝ᵥ x - v ⬝ᵥ x)| := by
    rw [abs_mul];ring
  rw [he]
  rcases le_total 0 (d * (u ⬝ᵥ x - v ⬝ᵥ x)) with h|h
  · exact ⟨_,_,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,(abs_of_nonneg h).symm⟩
  exact ⟨_,_,⟨v,hv,rfl⟩,⟨u,hu,rfl⟩,by rw [abs_of_nonpos h];ring⟩

theorem last_width {i : Fin n} {d L : Vec n} (hr : 0 ≤ r) (hp : populated F)
    (hd : d ∈ halfDiff (F i)) (ho : d ⬝ᵥ x = 0) (hi : L i = 0)
    (hw : ∀ j, L j ≠ 0 → ∃ p ∈ halfDiff (F j), L j ≤ |p ⬝ᵥ x|)
    (he : R ≤ (∑ j, |d j| * L j) + r * mass d) : force q R 1 r F x := by
  obtain ⟨a,ha,b,hb,heq⟩ := hd
  have hab : b ⬝ᵥ x = a ⬝ᵥ x := by
    rw [heq,smul_dotProduct,sub_dotProduct,smul_eq_mul] at ho
    linarith
  have hm : ∀ j, ∃ u v : ℝ, (fiber (F j) x u).Nonempty ∧ (fiber (F j) x v).Nonempty ∧
      (j = i → u = a ⬝ᵥ x ∧ v = a ⬝ᵥ x) ∧ 2 * (|d j| * L j) ≤ d j * (u-v) := by
    intro j
    by_cases h : j = i
    · subst j
      exact ⟨_,_,⟨a,ha,rfl⟩,⟨a,ha,rfl⟩,fun _ => ⟨rfl,rfl⟩,by simp [hi]⟩
    by_cases h0 : L j = 0
    · obtain ⟨p,hp⟩ := hp j
      exact ⟨_,_,⟨p,hp,rfl⟩,⟨p,hp,rfl⟩,fun e => (h e).elim,by simp [h0]⟩
    obtain ⟨p,hp,hl⟩ := hw j h0
    obtain ⟨u,v,hu,hv,hz⟩ := orient_two (d j) hp x
    exact ⟨u,v,hu,hv,fun e => (h e).elim,by rw [hz,←mul_assoc];gcongr⟩
  choose y z hy hz he' hgap using hm
  have ht : d ∈ halfDiff (fiber (F i) x (a ⬝ᵥ x)) :=
    ⟨a,⟨ha,rfl⟩,b,⟨hb,hab⟩,heq⟩
  apply last_two (d := d) (y := y) (z := z) hr
  · exact ⟨hy,i,by rw [(he' i rfl).1];exact ht⟩
  · exact ⟨hz,i,by rw [(he' i rfl).2];exact ht⟩
  have hl : 2 * (∑ j, |d j| * L j) ≤ |d ⬝ᵥ (y-z)| := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun j _ => hgap j)).trans (le_abs_self _)
  linarith

