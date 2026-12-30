module

public import PeakReview.Proofs.GapTerms
public import PeakReview.Proofs.SimplexEdge

/-! Local correctness of the common multipliers and reconstruction on both children of every section split. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

variable {z : SecKey} {w : SectionData} {i j : Fin 2} {g p q x y : ℝ}

variable {m : Multiplier} {s : Simplex 5} {root : SectionRoot} {v : Vec 5}
  {a b : Polarized} {t r : ℝ} {d ss : ℤ} {Q : Poly5}

theorem interpolate : Claim.interpolate := by
  intro z root s m w hd hw _ hr h
  have d := data hd
  have ht := accepted h
  obtain ⟨hc,he⟩ := ht.at_actual d hw hr
  rw [d.identify] at he
  exact ⟨ht.alt,ht.d,ht.zpos,ht.znum,_,ht.aux_eq hc,he⟩

theorem sectionLocal : Claim.sectionLocal := by
  intro z root s m w hd hw hp hr ht
  obtain ⟨_,_,hz,hz',g,hg,h⟩ := interpolate _ _ _ _ _ hd hw hp hr ht
  have hpos := div_nonneg (show (0:ℝ) ≤ m.zNum by exact_mod_cast hz')
    (show (0:ℝ) ≤ m.zDen by exact_mod_cast hz.le)
  have hng := mul_nonpos_of_nonneg_of_nonpos hpos ((transfer z w hd).2.2.2 _ g hg)
  rw [(data hd).zero,mul_zero,add_zero] at h
  apply nonneg_of_mul_nonneg_right _ (mul_pos (mul_pos zero_lt_two (data hd).k) (data hd).p)
  exact le_trans h (add_le_of_nonpos_right hng)

theorem by_witness (hd : sectionDomain z w) (hw : coveredSection z root w)
    (proof : SectionWitness) (k : ℕ) (hp : positiveLast s) (hr : represents s w.base)
    (h : checkSection z root k s proof = true) : sectionGoal z w := by
  induction proof generalizing k s with
  | leaf m =>
    rw [checkSection] at h
    exact ⟨m.alternate,(accepted h).alt,sectionLocal _ _ _ _ _ hd hw hp hr h⟩
  | split l r ih ih' =>
    cases k with
    | zero => rw [checkSection] at h;contradiction
    | succ k =>
      dsimp only [checkSection] at h
      obtain ⟨hh,h₂⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨he,h₁⟩ := Bool.and_eq_true_iff.mp hh
      obtain ⟨hl,hr',hs⟩ := Poly.simplexSplit 4 s hp _ _ (bne_iff_ne.mp he)
      exact ((hs _).mp hr).elim (fun e => ih k hl e h₁) (fun e => ih' k hr' e h₂)

theorem sectionSound : Claim.sectionSound := by
  intro z root w hd hw proof ht
  exact by_witness hd hw proof 8 hw.1 hw.2.1 ht

theorem positive_of_trees (he : Claim.sectionEntry) (ht : Claim.sectionTrees) :
    Claim.sectionPositive := by
  intro z w hd
  obtain ⟨root,hr,hw⟩ := he z w hd
  obtain ⟨proof,hp⟩ := (ht z).2 root hr
  exact sectionSound _ _ _ hd hw proof hp

