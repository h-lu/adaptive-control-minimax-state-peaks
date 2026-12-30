module

public import PeakReview.Proofs.SecondReflection

/-! The standard square and the thinner parallelogram from an earlier observation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Reflect

variable {q v e f : Point} {X Y m l r k α β g h : ℝ}

variable {S T U : Set Point} {M : Plant 2} {w o : Point}

variable {F : ℕ → Rows 2} {A : Plant 2} {Z : ℕ → Point}

theorem span_center {B : Rows 2} (hs : spanBound D B) (hc : IsCompact (B i))
    (hp : p ∈ B i) (j : Fin 2) : |p j - center (B i) j| ≤ D := by
  rw [←dot_axis p j]
  exact (mid_bound hc hp (axis j)).trans (hs i j)

theorem standard_box {B : Rows 2} (hD : 0 < D) (hs : spanBound D B)
    (hc : ∀ i, IsCompact (B i)) :
    parallelBox (D • (1 : Plant 2)) B ∧ |(D • (1 : Plant 2)).det| = D^2 := by
  have he : (D • (1 : Plant 2)).det = D^2 := by rw [det_smul,det_one,mul_one,Fintype.card_fin]
  refine ⟨⟨by rw [he];positivity,?_⟩,by rw [he,abs_of_nonneg (sq_nonneg _)]⟩
  intro i
  refine ⟨center (B i),fun p hp => ⟨D⁻¹ • (p-center (B i)),?_,?_⟩⟩
  · intro j
    rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,abs_mul,abs_inv,abs_of_pos hD,
        inv_mul_le_iff₀ hD,mul_one]
    exact span_center hs (hc i) hp j
  rw [vecMul_smul,vecMul_one,smul_inv_smul₀ hD.ne',add_sub_cancel]

def basis (z : Point) (j : Fin 2) (D : ℝ) : Plant 2 :=
  Matrix.of fun i k => if k = 0 then z i else D⁻¹ * axis j i

theorem basis_det (z : Point) (i : Fin 2) (hD : 0 < D) :
    |(basis z (other i) D).det| = |z i|/D := by
  fin_cases i <;> simp [basis,other,axis,det_fin_two,abs_mul,abs_of_pos hD,div_eq_mul_inv]
  ring

theorem thin_box {B : Rows 2} (hD : 0 < D) (hs : spanBound D B)
    (hc : ∀ i, IsCompact (B i)) (hz : 0 < ‖z‖) (hb : ∀ i, ∀ p ∈ B i, |p ⬝ᵥ z-y i| ≤ 1) :
    ∃ M, parallelBox M B ∧ |M.det| = D/‖z‖ := by
  obtain ⟨i,hi⟩ := norm_attained (by decide : 1 ≤ 2) z
  let N := basis z (other i) D
  have hn : |N.det| = ‖z‖/D := (basis_det z i hD).trans (by rw [hi])
  have hn' : N.det ≠ 0 := abs_pos.mp (hn.symm ▸ div_pos hz hD)
  have hm : |N⁻¹.det| = D/‖z‖ := by
    rw [det_nonsing_inv,Ring.inverse_eq_inv,abs_inv,hn,inv_div]
  refine ⟨N⁻¹,⟨abs_pos.mp (hm.symm ▸ div_pos hD hz),?_⟩,hm⟩
  intro l
  let c := center (B l) (other i)
  let o := pt i ((y l-c*z (other i))/z i) c
  have hi' : z i ≠ 0 := abs_pos.mp (hi.symm ▸ hz)
  have ho : o ⬝ᵥ z = y l := by rw [dot i];simp [o,div_mul_cancel₀ _ hi']
  refine ⟨o,fun p hp => ⟨(p-o) ᵥ* N,?_,?_⟩⟩
  · intro j
    fin_cases j
    · change |(p-o) ⬝ᵥ z| ≤ 1
      rw [sub_dotProduct,ho];exact hb l p hp
    change |(p-o) ⬝ᵥ (D⁻¹ • axis (other i))| ≤ 1
    rw [dotProduct_smul,smul_eq_mul,dot_axis,Pi.sub_apply,abs_mul,abs_inv,abs_of_pos hD,
      inv_mul_le_iff₀ hD,mul_one]
    rw [show o (other i)=c by simp [o]]
    exact span_center hs (hc l) hp _
  rw [vecMul_vecMul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn'),vecMul_one,add_sub_cancel]

theorem reflections : Claim.reflections := by
  intro D hD F x A h hs
  have hc (i) := ((h.1 0 (by decide)).2.1 i).1
  refine ⟨?_,⟨_,standard_box hD hs hc⟩,fun z y hz hb => thin_box hD hs hc hz hb⟩
  intro M hm
  apply block_end h (by positivity)
  intro i p d q hp hd hq
  linarith [(block_chain h hs).bound hm hp hd hq]

