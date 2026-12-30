module

public import PeakReview.Proofs.Sliced
public import PeakReview.Proofs.CutPair
public import PeakReview.Proofs.AffineRad

/-! Upper and lower values and the radius of the exact observation slice. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Slab

variable {F G : Rows 2} {S T : Set Point} {q e h g m l r w : ℝ} {v f L : Point} {A B C J N M ε X Y low : ℝ}

theorem caps_of (hf : f ∈ sliced z C A B e) : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ e :=
  ⟨(abs_nonneg _).trans hf.1,(abs_nonneg _).trans hf.2.1,(abs_nonneg _).trans hf.2.2⟩

theorem cap_attained (hn : (sliced z C A B e).Nonempty) (L : Point) :
    IsGreatest (evals (sliced z C A B e) L) (supportAt L z C A B e) := by
  obtain ⟨f,hf⟩ := hn
  obtain ⟨ha,hb,he⟩ := caps_of hf
  rw [support_eq ha hb he ⟨f,hf⟩]
  exact slab _ _ _ _ _ _ ha hb he ⟨f,hf⟩

theorem support (hf : f ∈ sliced z C A B e) (L : Point) :
    f ⬝ᵥ L ≤ supportAt L z C A B e := (cap_attained ⟨_,hf⟩ L).2 (eval_mem hf L)

theorem opposite (hf : f ∈ sliced z C A B e) : -f ∈ sliced z (-C) A B e := by
  simp only [sliced,Set.mem_ofPred_eq,Pi.neg_apply,abs_neg,neg_dotProduct,neg_sub_neg]
  exact ⟨hf.1,hf.2.1,by rw [abs_sub_comm];exact hf.2.2⟩

theorem lower_support (hf : f ∈ sliced z C A B e) (L : Point) :
    -(f ⬝ᵥ L) ≤ supportAt L z (-C) A B e := by
  rw [←neg_dotProduct];exact support (opposite hf) L

theorem central (hf : f ∈ sliced z 0 A B e) (L : Point) :
    |f ⬝ᵥ L| ≤ supportAt L z 0 A B e :=
  abs_le'.mpr ⟨support hf L,by simpa using lower_support hf L⟩

theorem bottom (hn : (sliced z C A B e).Nonempty) (L : Point) :
    sInf (evals (sliced z C A B e) L) = -supportAt L z (-C) A B e := by
  obtain ⟨f,hf⟩ := hn
  obtain ⟨p,hp,he⟩ := (cap_attained ⟨_,opposite hf⟩ L).1
  apply IsLeast.csInf_eq
  refine ⟨⟨-p,by simpa only [neg_neg] using opposite hp,?_⟩,?_⟩
  · exact (neg_dotProduct p L).trans (congrArg Neg.neg he)
  rintro _ ⟨q,hq,rfl⟩
  exact neg_le.mp (lower_support hq L)

theorem single_eq (z v : Point) (i) : single z v i = sliced z (v i) 1 1 1 := by
  ext f
  change ((∀ j, |f j| ≤ 1) ∧ _) ↔ _
  exact ⟨fun h => ⟨h.1 0,h.1 1,h.2⟩,fun h => ⟨by intro j;fin_cases j;exact h.1;exact h.2.1,h.2.2⟩⟩

theorem single_mid (hn : (single z v i).Nonempty) (L : Point) :
    mid (evals (single z v i) L) =
      (supportAt L z (v i) 1 1 1-supportAt L z (-v i) 1 1 1)/2 := by
  rw [single_eq] at hn ⊢
  rw [mid,bottom hn,sub_eq_add_neg];rfl

theorem single_rad (hn : (single z v i).Nonempty) (L : Point) :
    rad (evals (single z v i) L) = measuredRad L z |v i| := by
  rw [single_eq] at hn ⊢
  rw [rad,bottom hn,sub_neg_eq_add,measuredRad]
  rcases le_total 0 (v i) with h|h
  · rw [abs_of_nonneg h];rfl
  rw [abs_of_nonpos h,neg_neg,add_comm];rfl

