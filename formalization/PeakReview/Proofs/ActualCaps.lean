module

public import PeakReview.Proofs.SignedPair

/-! Only signed differences from retained rows are put in the relaxed slab. -/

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

theorem represented (hf : f ∈ difference h I) :
    ∃ p ∈ h.active I.row, ∃ u ∈ h.active I.row, (I = .star → p = h.p) ∧
      ∃ σ : ℝ, |σ|=1 ∧ f = sep σ p u := by
  obtain ⟨p,hp,u,hu,he,hf⟩ := hf
  refine ⟨p,hp,u,hu,he,?_⟩
  rcases hf with rfl|rfl
  · exact ⟨1,abs_one,by rw [sep,one_div]⟩
  exact ⟨-1,by norm_num,by rw [sep,neg_div,one_div,neg_smul,←smul_neg,neg_sub]⟩

theorem cap_apply (h : Later) (I : Family) (j : Fin 2) (ha : 0 ≤ h.a) (hb : 0 ≤ h.b) :
    caps h I j = if I = .star then 1-|h.dir j|/2 else 1 := by
  unfold caps
  split
  · fin_cases j <;> simp [Later.dir,planePair,abs_of_nonneg ha,abs_of_nonneg hb]
  fin_cases j <;> rfl

theorem Data.cap_row (H : Data d h) (I : Family) (hσ : |σ|=1)
    (hp : p ∈ h.active I.row) (hu : u ∈ h.start I.row) (hi : I=.star → p=h.p) (j) :
    |sep σ p u j| ≤ caps h I j := by
  rw [cap_apply h I j H.a H.b]
  split
  next he =>
    rw [hi he]
    exact sep_center hσ (H.dir_bound _) ((H.start _).2.2.2 hu)
  exact sep_coord hσ ((H.active _).2.2.2 hp) ((H.start _).2.2.2 hu) j

theorem Data.relaxed (H : Data d h) (I : Family) :
    difference h I ⊆ StatePeaks.relaxed h I := by
  intro f hf
  obtain ⟨p,hp,u,hu,hi,σ,hσ,rfl⟩ := represented hf
  have hc := H.cap_row I hσ hp (H.start_sub _ hu) hi
  refine ⟨hc 0,hc 1,?_⟩
  rw [sub_zero,signed_value hσ,slabWidth]
  split
  next he =>
    subst I
    rw [hi rfl]
    exact half_width H.activePair hu (H.width_z 0)
  rw [sub_zero]
  exact H.width_z I.row _ hp _ hu

theorem Data.outer (H : Data d h) (hf : f ∈ difference h I) (L : Point) :
    |f ⬝ᵥ L| ≤ capSupport h I L := Slab.central (H.relaxed I hf) L

theorem Data.slice_bound (H : Data d h) (hd : d ≠ 2) (hf : f ∈ difference h I) (L : Point) :
    |f ⬝ᵥ L| ≤ rowBound d h I L := by
  obtain ⟨p,hp,u,hu,hi,σ,hσ,rfl⟩ := represented hf
  rw [(H.single hd).2] at hp hu
  rw [signed_value hσ,rowBound,ite_eq_right hd]
  split
  next he =>
    subst I
    rw [hi rfl]
    exact Slab.half (H.single_tight hd) hu L
  exact Slab.paired_values hu hp L

