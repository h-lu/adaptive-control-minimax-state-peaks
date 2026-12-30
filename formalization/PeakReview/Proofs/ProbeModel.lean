module

public import PeakReview.Proofs.ProbePair

/-! A normalized two-step probe prior to fixing the signs. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Blocks

open Store

variable {r : Run} {v f : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool}

variable {lam : ℝ} {ε g : Point} {B : Probe} {H : Plant 2}

structure Unoriented (B : Probe) : Prop where
  rows : ∀ j, |B.H B.i j|+|B.d j| ≤ 1 ∧ |B.H (other B.i) j| ≤ 1
  noise : ‖B.w‖ ≤ 1
  budget : |B.w B.i|+|B.d ⬝ᵥ B.z| ≤ 1

theorem Raw.model (h : Raw r t z lam) (hr : r.valid) (hf : both r t i f) (hg : both r t i g) :
    ∃ B : Probe, ∃ w : Point, B.i = i ∧ B.z = z ∧ B.x = r.x t ∧ Unoriented B ∧
      B.survives r.D w ∧ B.second r.D lam w = r.x (t+1) ∧
      |(f-g) ⬝ᵥ r.x (t+1)|/2 = |r.D*(B.d ⬝ᵥ r.x (t+1))| := by
  let f' := normRow r.D f
  let g' := normRow r.D g
  let H := combo i r f' g'
  let d := gap f' g'
  let B : Probe := ⟨i,H,d,z,r.x t-H *ᵥ z⟩
  let w := r.x (t+1)-r.D • (H *ᵥ r.x t - lam • r.x t)
  have hx : B.x = r.x t := add_sub_cancel _ _
  have hf' : f' ∈ single z (r.x t) i := h.rows i _ hf
  have hg' : g' ∈ single z (r.x t) i := h.rows i _ hg
  have ha := joint_bound z (r.x t) (i := i) (f := f') (g := g') hf'.2 hg'.2 r
    (fun j => (h.rows j _ (both_true hr _ _)).2)
  refine ⟨B,w,rfl,rfl,hx,⟨?_,ha.1,ha.2⟩,?_,?_,?_⟩
  · intro j
    change |combo i r f' g' i j|+|gap f' g' j| ≤ 1 ∧ |combo i r f' g' (other i) j| ≤ 1
    rw [combo_self,combo_other]
    exact ⟨pair_bound hf'.1 hg'.1 j,normalize (pos hr) (hr.2.1 (other i)) j⟩
  · have hh := joint_bound _ _ (h.second_row hr hf) (h.second_row hr hg) r
      (fun j => h.second_row hr (both_true hr t j))
    dsimp only at hh
    rw [remove_scale,dotProduct_smul,smul_eq_mul,abs_mul,abs_of_pos (pos hr)] at hh
    rw [Probe.survives,Probe.s,hx]
    exact hh
  · rw [Probe.second,hx]
    exact add_sub_cancel _ _
  change _ = |r.D*(gap (normRow r.D f) (normRow r.D g) ⬝ᵥ r.x (t+1))|
  rw [←smul_eq_mul,←smul_dotProduct,gap,smul_comm,smul_sub,undo (pos hr),undo (pos hr),
    smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  ring

theorem reorient_data (h : Unoriented B) :
    ∃ ε, signs ε ∧ (reorient ε B).data := by
  let ε : Point := fun j => StatePeaks.sign (B.d j)
  have he : signs ε := fun _ => sign_abs _
  have ha (j) : signed ε B.d j = |B.d j| := outward_mul _
  have hb (i j) : |conjugate ε B.H i j| = |B.H i j| := by
    change |ε i * B.H i j * ε j| = _
    rw [abs_mul,abs_mul,he i,he j,one_mul,mul_one]
  refine ⟨ε,he,?_,?_,?_⟩
  · intro j
    simp only [reorient,ha,hb]
    exact ⟨abs_nonneg _,h.rows j⟩
  · rw [reorient,signed_norm he];exact h.noise
  simp only [reorient,abs_sign he,dot_sign he];exact h.budget

