module

public import PeakReview.Proofs.ForwardCut

/-! Preservation through the three forward projections and all cuts of a terminal node. -/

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

namespace E7

local notation "N₀" => tScale
variable {J I : ZI} {i : Fin 32} {j : Fin 2} {p : Bool}

theorem project_ok (ht : termDomain D H) (hn : ¬termGoal H)
    (hz : rayIn N₀ P H.z) (hv : rayIn N₀ Q H.v) (hx : rayIn N₀ T H.x)
    (ha : magIn N₀ X H.a) (hb : magIn N₀ Y H.b) (hq : holdsI N₀ Z H.q)
    (ha' : X.hi ≤ N₀) (hb' : Y.hi ≤ N₀) (hl : N₀/4 ≤ Z.lo) :
    ∃ c, project D P Q T X Y Z = some c ∧ inCell N₀ c (termCoords H) ∧
      subcell (cell9 P Q T X Y Z) c := by
  have h := data ht
  have h₀ := (num tpos).le
  have hg : (N₀:ℝ)*H.g ≤ N₀ := mul_le_of_le_one_right h₀ h.g1
  have hr : (N₀:ℝ)*H.r ≤ Z.hi := (mul_le_mul_of_nonneg_left h.rq h₀).trans hq.2
  have hs : (N₀:ℝ)*H.s ≤ (roundUp (Z.hi*Z.hi) N₀ : ℝ) :=
    (mul_le_mul_of_nonneg_left h.s h₀).trans (square_up tpos h.qpos.le hq.2)
  obtain ⟨hx₀,sx₀⟩ := min_norm tpos hx (hq.1.trans (mul_le_mul_of_nonneg_left h.x h₀))
  obtain ⟨z,a₁,b₁,ez,hz',ha₁,hb₁,sz,sa₁,sb₁⟩ := contract tpos hz ha hb hg
  obtain ⟨v,a₂,b₂,ev,hv',ha₂,hb₂,sv,sa₂,sb₂⟩ := contract tpos hv ha₁ hb₁ hr
  obtain ⟨x,a₃,b₃,ex,hx',ha₃,hb₃,sx,sa₃,sb₃⟩ := contract tpos hx₀ ha₂ hb₂ hs
  have sa := (sa₁.trans sa₂).trans sa₃
  have sb := (sb₁.trans sb₂).trans sb₃
  obtain ⟨c,hc,hi,hsub⟩ := advance_ok ht hn hz' hv' hx' ha₃ hb₃ hq
    (sa.2.trans ha') (sb.2.trans hb') hl
  have hv₀ := in9 (H := H) hz' hv' hx' ha₃ hb₃ hq
  refine ⟨c,?_,hi,sub_trans (induced hv₀ (sub9 sz sv (sx₀.trans sx) sa sb (sub.refl _))) hsub⟩
  simp only [project,guard,ray_ok hx₀,↓reduceIte,ez,ev,ex,hc,
    Option.bind_eq_bind,Option.pure_def,Option.bind]

theorem run_ok (ht : termDomain D H) (hn : ¬termGoal H)
    (hz : rayIn N₀ P H.z) (hv : rayIn N₀ Q H.v) (hx : rayIn N₀ T H.x)
    (ha : magIn N₀ X H.a) (hb : magIn N₀ Y H.b) (hq : holdsI N₀ Z H.q)
    (ha' : X.hi ≤ N₀) (hb' : Y.hi ≤ N₀) (hs : sub (termQ D) Z) :
    ∃ c, run D P Q T X Y Z = some c ∧ inCell N₀ c (termCoords H) ∧
      subcell (cell9 P Q T X Y Z) c := by
  obtain ⟨z,v,q,he,hz',sz,hv',sv,hq',sq⟩ := start_ok ht hz hv hq hs
  obtain ⟨c,hc,hi,hsub⟩ := project_ok ht hn hz' hv' hx ha hb hq' ha' hb' (modest (hs.trans sq)).1
  have h₀ := in9 (H := H) hz' hv' hx ha hb hq'
  refine ⟨c,?_,hi,sub_trans (induced h₀ (sub9 sz sv (raySub.refl _)
    (sub.refl _) (sub.refl _) sq)) hsub⟩
  simp only [run,he,Option.bind_eq_bind,Option.bind,hc]

