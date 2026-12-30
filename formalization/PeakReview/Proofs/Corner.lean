module

public import PeakReview.Proofs.ThirdState

/-! Necessary commands at signed corners and the two opposing second observations. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

theorem corner_bound (hD : 0 < D) (hK : K [0]=0) (hk : through D K 3 = V 2 3 D)
    (hx : ∀ i, |x i| = 1) (i : Fin 2) {σ : ℝ} (hσ : |σ| = 1) :
    let u := K [0,x]
    let y := obs D 1 1 1 σ i x
    |K [0,x,u+y] i| + |diff D 1 i x ⬝ᵥ u + σ*(P D-1)| ≤ P D-1 := by
  let u := K [0,x]
  let y := obs D 1 1 1 σ i x
  let d := diff D 1 i x
  have h1 : ‖x-K [0]‖ ≤ 1 := by
    rw [hK,sub_zero,norm_iff zero_le_one];exact fun j => (hx j).le
  have hf : Feasible D 1 1 1 := ⟨zero_le_one,le_rfl,by simp,by simp⟩
  obtain ⟨hp,hp₁,hp₂⟩ := alternatives hD.le hx (i := i) (x := x)
    (coord_square (hx i)) (coord_square (hx _)) hf hσ
  have hm : focus D 1 σ i x = 0 := by ext j;simp [focus,pt]
  rw [hm,zero_add] at hp₁
  rw [hm,zero_sub] at hp₂
  have hl (p : Point) (ha : p ∈ update (prior 2 D) x y i) :
      |p ⬝ᵥ (u+y)+K [0,x,u+y] i| ≤ P D-1 := by
    obtain ⟨A,w,hA,hw,he⟩ := row_replay (K := K) (D := D) (a := p)
      (i := i) (h := [0,x,u+y]) rfl (by rw [second_rows _ h1];exact hp)
        (by rw [second_rows _ h1];exact ha)
    have hc : ENNReal.ofReal ‖state K A w 0 3‖ ≤ ENNReal.ofReal (P D) :=
      (state_le_cost hA hw le_rfl).trans (hk.trans (V_eq hD.le)).le
    have ht := (ENNReal.ofReal_le_ofReal_iff (P_pos hD.le).le).mp hc
    change 1+|p ⬝ᵥ (u+y)+K [0,x,u+y] i| ≤ ‖state K A w 0 3‖ at he
    linarith
  have hd : d ⬝ᵥ (u+y) = d ⬝ᵥ u+σ*(P D-1) := by
    rw [dotProduct_add,show d ⬝ᵥ y = _ from diff_obs hx D 1 1 1 σ i]
    unfold F P radius;ring
  have ha := hl d hp₁
  have hb := hl (-d) hp₂
  rw [add_comm,hd] at ha
  rw [neg_dotProduct,add_comm,←sub_eq_add_neg,hd] at hb
  exact abs_pair.mp ⟨ha,hb⟩

theorem cornerCommands : Claim.cornerCommands := by
  intro D hD K hK hk x hx
  let u := K [0,x]
  have hP : 0 ≤ P D-1 := by unfold P; nlinarith
  have hd (i : Fin 2) : diff D 1 i x ⬝ᵥ u = 0 := by
    let a := diff D 1 i x ⬝ᵥ u
    have hb := corner_bound hD hK hk hx i (outward_abs a)
    have he : |a+outwardUnit a*(P D-1)| ≤ P D-1 :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans hb
    rw [outward_add _ hP] at he
    exact abs_eq_zero.mp (by linarith [abs_nonneg a] : |a|=0)
  refine ⟨⟨x 0*u 0,?_⟩,?_⟩
  · have he : x 0*u 0 = x 1*u 1 := by
      have ht := hd 0
      rw [dot 0,diff,at_self,at_other,show other 0 = 1 from rfl] at ht
      exact mul_left_cancel₀ hD.ne' (by linarith)
    change u = _
    ext i
    rw [Pi.smul_apply,smul_eq_mul]
    have h (j : Fin 2) : u j = x j*u j*x j := by
      rw [mul_comm (x j),mul_assoc,coord_square (hx j),mul_one]
    fin_cases i
    · exact h _
    rw [he];exact h _
  intro i σ hσ
  have hb := corner_bound hD hK hk hx i hσ
  dsimp only at hb
  rw [hd,zero_add,abs_mul,hσ,one_mul,abs_of_nonneg hP] at hb
  have he : obs D 1 1 1 σ i x = fun j => σ*x j*(if i=j then 1 else -(1+2*D)) := by
    ext j
    unfold obs radius
    split <;> ring
  rw [he] at hb
  apply abs_eq_zero.mp
  exact le_antisymm (by linarith) (abs_nonneg _)

