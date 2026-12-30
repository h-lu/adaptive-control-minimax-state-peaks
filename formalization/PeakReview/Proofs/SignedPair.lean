module

public import PeakReview.Proofs.TermWidths

/-! A common signed minimum witnesses both terms of the terminal separation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p : Point} {i j : Fin 2} {K : Policy 2}

namespace Terminal

open Cuts

variable {h : Later} {d : ℕ} {I : Family} {q g e m w σ : ℝ} {L f v δ : Point} {S : Set Point} {F : Rows 2}

theorem signed_member (hs : |σ| = 1) (hp : p ∈ h.active I.row) (hf : f ∈ h.active I.row)
    (hi : I = .star → p = h.p) : sep σ p f ∈ difference h I := by
  refine ⟨p,hp,f,hf,hi,?_⟩
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl|rfl
  · exact .inl (by rw [sep,one_div])
  exact .inr (by rw [sep,neg_div,one_div,neg_smul,←smul_neg,neg_sub])

theorem signed_pair_value (hs : |σ| = 1) (p f u L : Point) :
    |(p-u) ⬝ᵥ L|/2 = |(sep σ p f-sep σ u f) ⬝ᵥ L| := by
  rw [sep,sep,←smul_sub,sub_sub_sub_cancel_right,smul_dotProduct,smul_eq_mul,
    abs_mul,abs_div,hs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem signed_value (hs : |σ| = 1) (p f L : Point) :
    |sep σ p f ⬝ᵥ L| = |(p-f) ⬝ᵥ L|/2 := by
  rw [sep,smul_dotProduct,smul_eq_mul,abs_mul,abs_div,hs,
    abs_of_pos (by norm_num : (0:ℝ)<2)];ring

theorem terminalPair : Claim.terminalPair := by
  intro d h ht
  have H := data ht
  constructor
  · obtain ⟨f,hf,hmin,he,hk⟩ := separation H.active H.cut2
    refine ⟨f,hf,hmin,?_,?_,he,hk h.u (H.second 0 H.lower.1),?_⟩
    · exact signed_member (outward_abs _) (H.active_sub 0 H.center) hf (fun _ => rfl)
    · exact signed_member (I := .first) (outward_abs _) (H.active_sub 0 H.lower.1) hf (by simp)
    exact signed_pair_value (outward_abs _) h.p f h.u h.x
  have hl := H.second 1 H.member
  obtain ⟨f,hf,hmin,he,hk⟩ := separation H.active (zero_pair hl)
  rw [zero_dotProduct,abs_zero] at he hk
  refine ⟨f,hf,hmin,?_,?_,he,hk h.k (H.second 1 H.upper.1),?_⟩
  · exact signed_member (I := .second) (outward_abs _) H.single_l hf (by simp)
  · exact signed_member (I := .second) (outward_abs _) (H.active_sub 1 H.upper.1) hf (by simp)
  exact signed_pair_value (outward_abs _) h.l f h.k h.x

