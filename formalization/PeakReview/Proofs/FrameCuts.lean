module

public import PeakReview.Proofs.FrameRows

/-! Centered cuts and the selection rule in a fixed orientation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s a b c R q : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Rebase

open Blocks Store

variable {ε v f g : Point} {F H : Rows 2} {S T : Set Point} {r : Run} {k l t m : ℕ}

theorem norm_single (hn : populated (single z v)) : good 1 (single z v) :=
  update_good (prior_good _ zero_le_one) hn

theorem subset_push (i : Fin 2) (ε : Point) (hf : subsetRows F H) :
    subsetRows (push i ε F) (push i ε H) := fun _ => Set.image_mono (hf _)

theorem single_pop (hf : good 1 F) (hs : subsetRows F (single z v)) :
    populated (single z v) := fun j => ((hf j).1).mono (hs j)

theorem push_selection (h : signs ε) (i : Fin 2) (hf : StatePeaks.selected D z v F) :
    StatePeaks.selected D (frame i ε z) (frame i ε v) (push i ε F) := by
  have hh := norm_single (single_pop hf.1 hf.2.1)
  rw [StatePeaks.selected,←push_single h]
  refine ⟨push_good h i hf.1,subset_push _ _ hf.2.1,?_⟩
  intro j hj
  obtain ⟨hn,hc,_⟩ := hh (perm i j)
  unfold push at hj ⊢
  rw [(push_eval h i j hn hc v).2] at hj
  rw [hf.2.2 _ hj]

theorem push_cut (h : signs ε) (i : Fin 2) (hf : good 1 F)
    (hs : subsetRows H (centeredCut F z v q)) :
    subsetRows (push i ε H) (centeredCut (push i ε F) (frame i ε z) (frame i ε v) q) := by
  rintro j _ ⟨p,hp,rfl⟩
  obtain ⟨ha,hb⟩ := hs (perm i j) hp
  refine ⟨⟨p,ha,rfl⟩,?_⟩
  obtain ⟨hn,hc,_⟩ := hf (perm i j)
  rw [dev,push,rot_dot h,(push_eval h i j hn hc z).1,frame_at,←mul_sub,←mul_sub,abs_mul,h j,one_mul]
  exact hb

theorem prior_cut (z v : Point) :
    centeredCut (prior 2 1) z v 1 = single z v := by
  ext j p
  simp [centeredCut,dev,prior,prior_mid zero_le_one,single,update]

theorem push_prior (h : signs ε) (i : Fin 2) :
    push i ε (prior 2 1) = prior 2 1 := by
  ext j p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (rot_box h i j).mpr hq
  obtain ⟨q,rfl⟩ := onto h i j p
  exact fun hp => ⟨_,(rot_box h i j).mp hp,rfl⟩

theorem push_pair (h : signs ε) (hd : frame i ε (gap f g) = d)
    (hf : f ∈ F i) (hg : g ∈ F i) :
    pairIn (push i ε F 0) (rot i ε 0 (ave f g)) d := by
  have ha : rot i ε 0 f = rot i ε 0 (ave f g) + ε 0 • d := by
    rw [←hd,rot,rot,←smul_add]
    suffices hh : frame i ε f = frame i ε (ave f g)+frame i ε (gap f g) from congrArg _ hh
    simpa only [one_smul,pair_plus] using linear i ε (ave f g) (gap f g) 1 1
  have hb : rot i ε 0 g = rot i ε 0 (ave f g) - ε 0 • d := by
    rw [←hd,rot,rot,←smul_sub]
    suffices hh : frame i ε g = frame i ε (ave f g)-frame i ε (gap f g) from congrArg _ hh
    simpa only [one_smul,neg_smul,←sub_eq_add_neg,pair_minus] using linear i ε (ave f g) (gap f g) 1 (-1)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (h 0) with he|he
  · rw [he,one_smul] at ha hb
    exact ⟨⟨f,hf,ha⟩,⟨g,hg,hb⟩⟩
  rw [he,neg_smul,one_smul,←sub_eq_add_neg] at ha
  rw [he,neg_smul,one_smul,sub_neg_eq_add] at hb
  exact ⟨⟨g,hg,hb⟩,⟨f,hf,ha⟩⟩

