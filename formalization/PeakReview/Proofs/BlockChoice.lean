module

public import PeakReview.Proofs.Packing

/-! Compact families of still available operators, measured in independent Gaussian coordinates. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

open MeasureTheory Set Real ProbabilityTheory Module
open scoped RealInnerProductSpace
namespace Completion

variable {m k r : ℕ}

def Eligible (U : Frame n m) (W : Frame n r) (A : Op n n) (d c : ℝ)
    (F : Set (Euclid (m*r))) : Prop :=
  IsCompact F ∧ 0 < (normalLaw (m*r)).real F ∧
    ∀ z ∈ F, fits (prior n d) (mat (A + c • blockOp U W z))

theorem plus_bound {A B : Op n n} {a b c d : ℝ} (ha : fits (prior n a) (mat A))
    (hb : fits (prior n b) (mat B)) (hc : 0 ≤ c) (hd : a+c*b ≤ d) :
    fits (prior n d) (mat (A + c • B)) := by
  intro i j
  rw [map_add,map_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hc]
  exact (add_le_add (ha i j) (mul_le_mul_of_nonneg_left (hb i j) hc)).trans hd

theorem compact_coordinates (n : ℕ) :
    IsCompact {x : Euclid n | ∀ i, |x i| ≤ 2} := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hm : IsCompact (box n 2) := by
    rw [box_eq n (by norm_num)]; exact isCompact_closedBall _ _
  exact e.toHomeomorph.isClosedEmbedding.isCompact_preimage hm

theorem start_block (U : Frame n m) {A : Op n n} {d c : ℝ}
    (hc : 0 ≤ c) (ha : fits (prior n (d-2*c)) (mat A)) :
    ∃ F, Eligible U U A d c F ∧ exp (-(m:ℝ)^2 / 17) ≤ (normalLaw (m*m)).real F := by
  let F := {q | ∀ i, |embedBlock U U q i| ≤ 2}
  have hmass : exp (-(m:ℝ)^2 / 17) ≤ (normalLaw (m*m)).real F := by
    simpa only [Nat.cast_mul,sq,F] using slabMass _ _ (embedBlock U U)
  refine ⟨F,⟨(embedBlock U U).isometry.isClosedEmbedding.isCompact_preimage
    (compact_coordinates _),(exp_pos _).trans_le hmass,?_⟩,hmass⟩
  intro z hz
  apply plus_bound (b := 2) ha _ hc (by linarith)
  intro i j
  rw [←embedded_entry]
  exact hz _

variable {U : Frame n m} {W : Frame n (r+1)} {Y : Frame (r+1) r}
    {v : Euclid (r+1)} {A : Op n n} {d c : ℝ}

theorem split_compact (hv : ‖v‖ = 1) (hy : pull Y v = 0)
    {F : Set (Euclid (m*(r+1)))} (hc : IsCompact F) :
    IsCompact (splitBlock v Y m ⁻¹' F) := by
  apply Topology.IsClosedEmbedding.isCompact_preimage _ hc
  apply LinearMap.isClosedEmbedding_of_injective
  rw [LinearMap.ker_eq_bot']
  intro z hz
  have h := split_square hv hy z
  rw [hz,norm_zero] at h
  exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z.2‖]))
    (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z.1‖]))

theorem choose_image {F : Set (Euclid (m*(r+1)))} (h : Eligible U W A d c F)
    (hv : ‖v‖ = 1) (hy : pull Y v = 0) (I : Frame m r) (b : Euclid m)
    {p : ℕ} (hp : 0 < p) (he : Even p) (hl : p+2 ≤ r) :
    ∃ (q : Euclid m) (G : Set (Euclid (m*r))),
      Eligible U (W.comp Y) (A+c • shot (W v) (U q)) d c G ∧
      √((r:ℝ)/exp 1) * ((normalLaw (m*(r+1))).real F / (normalLaw (m*r)).real G)^(1/(p:ℝ))
        ≤ ‖pull I (q+b)‖ := by
  let R := splitBlock v Y m ⁻¹' F
  have hR : IsCompact R := split_compact hv hy h.1
  have hmass := Gauss.map_real (splitBlock v Y m).continuous_of_finiteDimensional.measurable
    (split_law hv hy m) h.1.measurableSet
  have hpos : 0 < ((normalLaw m).prod (normalLaw (m*r))).real R := h.2.1.trans_eq hmass
  obtain ⟨q,hq,hb⟩ := slice m (m*r) R hR hpos (spanFrame I) b p hp he
    (by rwa [dim_frame])
  let G := Prod.mk q ⁻¹' R
  refine ⟨q,G,⟨?_,hq,?_⟩,?_⟩
  · have hi : Isometry (Prod.mk q : Euclid (m*r) → Euclid m × Euclid (m*r)) :=
      Isometry.of_dist_eq (by intro x y;simp [Prod.dist_eq])
    exact hi.isClosedEmbedding.isCompact_preimage hR
  · intro z hz
    have ha := h.2.2 (splitBlock v Y m (q,z)) hz
    rwa [split_spread,smul_add,← add_assoc] at ha
  · rw [dim_frame] at hb
    rw [hmass,←frame_norm]
    exact hb

