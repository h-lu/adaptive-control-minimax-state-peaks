module

public import PeakReview.Proofs.SignedSlope

/-! Removing the common square scaling in the sharp estimate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Passive

variable {a b h m e f A B C F J X Y Z U W R M L T : ℝ}

open Reflect

variable {z p u d q v : Point} {μ ν : ℝ}

variable {x y s : Point} {i : Fin 2} {η D : ℝ} {F : ℕ → Rows 2}

theorem half_restore {p' u' o : Point}
    (hp : p=o+p' ᵥ* (D • (1 : Plant 2))) (hu : u=o+u' ᵥ* (D • (1 : Plant 2))) :
    half p u = D • half p' u' := by
  rw [hp,hu,vecMul_smul,vecMul_smul,vecMul_one,vecMul_one]
  unfold half
  module

theorem physical (hD : 0 < D) (h : Chain D F z x y)
    (hp : p+d ∈ F 2 i) (hm : p-d ∈ F 2 i) (hq : q ∈ F 2 (other i))
    (hu : u ∈ F 1 i) (hv : v ∈ F 1 (other i))
    (hs : ∀ j, |s j|=1) (hη : |η|=1) (hd : ∀ j, η*s j*d j = |d j|) :
    |d i| * (s i*(half p u ⬝ᵥ x)) + |d (other i)| * (s (other i)*(half q v ⬝ᵥ x)) ≤
      3*D^2+(2*D-|d (other i)|+|d i|/2)* |d ⬝ᵥ x| := by
  have hb := (standard_box hD h.span (fun j => (h.start j).compact)).1
  obtain ⟨o,ho⟩ := hb.2 i
  obtain ⟨w,hw⟩ := hb.2 (other i)
  obtain ⟨p',d',u',hp',hd',hu',h₁⟩ := (h.start i).first_pair ho
    ((h.next i).prior hp) ((h.next i).prior hm) hu
  obtain ⟨q',v',hq',hv',h₂⟩ := (h.start (other i)).second_pair hw ((h.next _).prior hq) hv
  have hur := (h.start i).center ho ((h.start i).prior hu) hu'
  rw [vecMul_smul,vecMul_one] at hd'
  have hd'' (j) : η*s j*d' j = |d' j| := by
    have he := hd j
    rw [hd',Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hD] at he
    exact mul_left_cancel₀ hD.ne' (by linarith)
  have he := signed_sharp (x := x) (i := i) h₁ h₂ hur rfl rfl hs hη hd''
  rw [half_restore hp' hu',half_restore hq' hv',hd']
  simp only [Pi.smul_apply,smul_eq_mul,smul_dotProduct,abs_mul,abs_of_pos hD]
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg D)]

