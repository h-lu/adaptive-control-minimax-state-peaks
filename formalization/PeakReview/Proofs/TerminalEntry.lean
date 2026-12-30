module

public import PeakReview.Proofs.OrientRoots

/-! All four normalized domains enter their full signed nine-dimensional cell. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

def termK (D : ℕ) : ℤ :=
  if D=0 then tScale else if D=2 then roundUp (12*tScale) 5 else 2*tScale
def termQ (D : ℕ) : ZI :=
  if D=3 then ⟨tScale/4,tScale/2⟩ else ⟨tScale/2,3*tScale/4⟩

theorem term_box (h : termDomain D H) :
    D < 4 ∧ (tScale:ℝ)*‖H.z‖ ≤ termK D ∧ holdsI tScale (termQ D) H.q := by
  rcases h.1 with ⟨rfl,⟨h₁,h₂⟩,hz,_⟩|⟨rfl,⟨h₁,h₂⟩,_,hz,_⟩|
    ⟨rfl,⟨h₁,h₂⟩,_,hz,_⟩|⟨rfl,h₁,h₂,hz,_⟩
  · norm_num [termK,termQ,tScale,holdsI]
    exact ⟨by linarith only [hz],by linarith only [h₁],by linarith only [h₂]⟩
  · have ht : 1/H.q ≤ 2 := (div_le_iff₀ (by linarith only [h₁])).mpr (by linarith only [h₁])
    norm_num [termK,termQ,tScale,holdsI]
    exact ⟨by linarith only [hz,ht],by linarith only [h₁],by linarith only [h₂]⟩
  · have ht : 3/(2-H.q) ≤ 12/5 :=
      (div_le_iff₀ (by linarith only [h₂])).mpr (by linarith only [h₂])
    norm_num [termK,termQ,tScale,holdsI,roundUp]
    exact ⟨by linarith only [hz,ht],by linarith only [h₁],by linarith only [h₂]⟩
  norm_num [termK,termQ,tScale,holdsI]
  exact ⟨by linarith only [hz],by linarith only [h₁],by linarith only [h₂]⟩

theorem cut_norm {R S : Rows 2} (hr : good 1 R) (hs : good 1 S)
    (hc : subsetRows S (centeredCut R z v a)) : ‖v‖ ≤ a+oneNorm z := by
  have hu (i) : |v i| ≤ a+oneNorm z := by
    obtain ⟨f,hf⟩ := (hs i).1
    have hp := hc i hf
    exact (Cuts.cut_magnitude hp).trans (add_le_add le_rfl
      ((mid_bound (hr _).2.1 hp.1 _).trans (radius_cap hr _ _)))
  rw [norm_max]
  exact max_le (hu 0) (hu 1)

theorem termEntry : Claim.termEntry := by
  intro d h ht
  have H := data ht
  obtain ⟨hd,hz,hq⟩ := term_box ht
  obtain ⟨p₁,hp₁⟩ := on_ray h.z
  obtain ⟨p₂,hp₂⟩ := on_ray h.v
  obtain ⟨p₃,hp₃⟩ := on_ray h.x
  obtain ⟨i,he,h₁,h₂,h₃⟩ := term_signs ⟨d,hd⟩ p₁ p₂ p₃
  change i.val/8 = d at he
  subst p₁ p₂ p₃
  have hv := entry_next tpos hz (cut_norm H.start H.active H.first)
  have hx := unit_next tpos hv (cut_norm H.active H.next H.second) hq.2
  rw [add_comm (termQ d).hi] at hx
  refine ⟨i,he,⟨hp₁,hp₂,hp₃⟩,?_⟩
  have hc := in9 (H := h) (ray_unit tpos hp₁ hz) (ray_unit tpos hp₂ hv) (ray_unit tpos hp₃ hx)
    (inside tpos ⟨H.a,H.a1⟩) (inside tpos ⟨H.b,H.b1⟩) hq
  simpa only [termRoot,he,termK,termQ,unitI,cell9] using hc

