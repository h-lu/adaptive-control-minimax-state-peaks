module

public import PeakReview.Proofs.Width

/-! A normalized cofactor pair from any selected nonzero minor, including the noise gain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower

variable {D R q r : ℝ} {F G : Rows n} {x u : Vec n} {t : ℕ}

open Attack

theorem cofactor_pair (hn : 1 ≤ n) (x : ℕ → Vec n) (s : Fin (t+1) → Fin n)
    (k : Fin n) (hk : ∀ i, s i ≠ k) (hm : 0 < |minor x s|) (hb : 0 < largest x t) :
    ∃ d p : Vec n, ‖d‖ = 1 ∧ p ∈ box n 1 ∧
      (∀ i, 1 ≤ i → i ≤ t+1 → d ⬝ᵥ x i = 0) ∧
      (∀ i, 1 ≤ i → i ≤ t → p ⬝ᵥ x i = 0) ∧
      |minor x s| / largest x t ≤ |d k| * |p ⬝ᵥ x (t+1)| := by
  have hm' := hm.trans_le (minor_le x s)
  let c := gradient x (Fin.cons k s)
  have hc : c k = minor x s := grad_new x s k hk
  have hp : 0 < ‖c‖ := hm.trans_le (hc ▸ abs_coord c k)
  have hi : Function.Injective (Fin.cons k s : Fin (t+1+1) → Fin n) :=
    Fin.cons_injective_of_injective (by rintro ⟨j,hj⟩;exact hk j hj)
      (inj_minor x (abs_pos.mp hm))
  have hu : ‖c‖ ≤ largest x (t+1) := (norm_iff hm'.le).mpr (grad_bound x _ hi)
  obtain ⟨p,hp1,hpo,he⟩ := Attack.normalized x hn hb hm'
  refine ⟨‖c‖⁻¹ • c,p,?_,(norm_iff zero_le_one).mp hp1,?_,hpo,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  · intro i h1 h2
    rw [smul_dotProduct,show c ⬝ᵥ x i = 0 from grad_past x _ h1 h2,smul_zero]
  rw [he,abs_of_pos (div_pos hm' hb),Pi.smul_apply,smul_eq_mul,abs_mul,hc,abs_inv,
    abs_of_pos hp,←mul_div_assoc,div_le_div_iff_of_pos_right hb,inv_mul_eq_div]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  exact mul_le_mul_of_nonneg_left hu hm.le

theorem pair3 (s z : Vec 3) (hs : 0 < ‖s‖) (hm : 0 < s 0*z 1-s 1*z 0) :
    ∃ d p : Vec 3, ‖d‖ = 1 ∧ p ∈ box 3 1 ∧
      d ⬝ᵥ s = 0 ∧ d ⬝ᵥ z = 0 ∧ p ⬝ᵥ s = 0 ∧
      (s 0*z 1-s 1*z 0) / ‖s‖ ≤ |d 2| * |p ⬝ᵥ z| := by
  let x : ℕ → Vec 3 := fun i => if i = 1 then s else z
  have hx : largest x 1 = ‖s‖ := largest_one x (by decide)
  let e : Fin 2 → Fin 3 := ![1,0]
  have he : minor x e = s 0*z 1-s 1*z 0 := by
    rw [minor,Matrix.det_fin_two]
    change z 1*s 0 - s 1*z 0 = _
    ring
  obtain ⟨d,p,hd,hp,ho,ho',h⟩ := cofactor_pair (by decide : 1 ≤ 3) x e 2
    (by intro i;fin_cases i <;> decide) (by rwa [he,abs_of_pos hm]) (by rwa [hx])
  rw [he,hx,abs_of_pos hm] at h
  exact ⟨d,p,hd,hp,ho 1 le_rfl (by decide),ho 2 (by decide) le_rfl,
    ho' 1 le_rfl le_rfl,h⟩

