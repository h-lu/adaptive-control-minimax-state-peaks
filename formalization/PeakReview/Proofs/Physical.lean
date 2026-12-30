module

public import PeakReview.Proofs.ModeTest

/-! Physical units for the translated slice and the corresponding stored file. -/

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

def inflate (D : ℝ) (c : Point) (S : Set Point) : Set Point :=
  (fun f => D • (c + f)) '' S

def normRow (D : ℝ) (p : Point) := D⁻¹ • p
theorem normalize (hD : 0 < D) (hp : p ∈ box 2 D) : normRow D p ∈ box 2 1 := by
  intro i
  rw [normRow,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hD,inv_mul_le_iff₀ hD,mul_one]
  exact hp i

theorem unnormalize (hD : 0 < D) (hp : normRow D p ∈ box 2 1) : p ∈ box 2 D := by
  intro i
  have he := hp i
  rw [normRow,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hD,inv_mul_le_iff₀ hD,mul_one] at he
  exact he

theorem undo (hD : 0 < D) (p : Point) : D • normRow D p = p := smul_inv_smul₀ hD.ne' _

theorem eval_norm (hD : 0 < D) (p z : Point) : normRow D p ⬝ᵥ (D • z) = p ⬝ᵥ z := by
  rw [dotProduct_smul,←smul_dotProduct,undo hD]

theorem translated_box (hD : 0 < D) :
    p-D • d ∈ box 2 D ↔ normRow D p-d ∈ box 2 1 := by
  have he : normRow D (p-D • d) = normRow D p-d := by
    rw [normRow,smul_sub,inv_smul_smul₀ hD.ne'];rfl
  rw [←he]
  exact ⟨normalize hD,unnormalize hD⟩

theorem mem_inflate (hD : 0 < D) (hc : D*(d ⬝ᵥ z) = -u i) :
    p ∈ inflate D d (single (D • z) v i) ↔
    p-D • d ∈ box 2 D ∧ |p ⬝ᵥ z-(v-u) i| ≤ 1 := by
  rw [translated_box hD]
  have he : (normRow D p-d) ⬝ᵥ (D • z)-v i = p ⬝ᵥ z-(v-u) i := by
    rw [sub_dotProduct,eval_norm hD,dotProduct_smul,smul_eq_mul,hc,Pi.sub_apply];ring
  rw [←he]
  change p ∈ inflate _ _ _ ↔ normRow D p-d ∈ single (D • z) v i
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [normRow,inv_smul_smul₀ hD.ne',add_sub_cancel_left];exact hq
  exact fun hh => ⟨_,hh,by dsimp only;rw [add_sub_cancel,undo hD]⟩

theorem file_box (D : ℝ) (d p : Point) :
    (∀ j, D*(d j-1) ≤ p j ∧ p j ≤ D*(d j+1)) ↔ p-D • d ∈ box 2 D := by
  change _ ↔ ∀ j, |p j - D*d j| ≤ D
  simp only [abs_le]
  exact forall_congr' fun j => by constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem stored_selection (hD : 0 < D) (hc : ∀ i, D*(M.G i ⬝ᵥ M.z) = -M.u i) :
    readRows (selectFiles D M v force) =
      switchedRows D (readRows (lastTwo D M v)) (decode M) v force := by
  funext i
  change readFile (selectFiles D M v force i) = if force = true ∨
      rad (evals (single (D • M.z) v i) v) ≤ 2+2*D then
      inflate D (M.G i) (single (D • M.z) v i) else readFile (lastTwo D M v i)
  rw [selectFiles]
  split
  · ext p
    rw [mem_inflate hD (hc i)]
    simp only [readFile,Set.mem_ofPred_eq,file_box,seen_iff,blank_ok,and_true,Pi.sub_apply]
  rfl

