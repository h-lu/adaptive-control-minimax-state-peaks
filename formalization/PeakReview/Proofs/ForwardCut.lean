module

public import PeakReview.Proofs.ForwardPlan
public import PeakReview.Proofs.LastFinish

/-! The first projection is sampled before the V cap and the second after the cap. -/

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

theorem v_cut (ht : termDomain D H) (hz : rayIn N₀ P H.z) (hv : rayIn N₀ Q H.v)
    (ha : magIn N₀ X H.a) (hb : magIn N₀ Y H.b) (hg : (g:ℝ) ≤ N₀*H.g) :
    rayIn N₀ (vCut D P Q X Y g) H.v ∧ raySub Q (vCut D P Q X Y g) := by
  obtain ⟨ha₁,hb₁,_,_,_,hx,hy,hx',_⟩ := laterBounds _ _ ht
  unfold vCut
  dsimp only
  refine ray_cap hv ?_ (box_up tpos hz hy)
  split
  · exact half_first_up tpos hz ha₁ hb₁ ha.2.1 hb.2.1 hg hx
  next hd => exact first_up tpos hz ha₁ hb₁ ha.2.1 hb.2.1 hg (hx' hd)

theorem advance_ok (ht : termDomain D H) (hn : ¬termGoal H)
    (hz : rayIn N₀ P H.z) (hv : rayIn N₀ Q H.v) (hx : rayIn N₀ T H.x)
    (ha : magIn N₀ X H.a) (hb : magIn N₀ Y H.b) (hq : holdsI N₀ Z H.q)
    (ha' : X.hi ≤ N₀) (hb' : Y.hi ≤ N₀) (hl : N₀/4 ≤ Z.lo) :
    ∃ c, advance D P Q T X Y Z = some c ∧ inCell N₀ c (termCoords H) ∧
      subcell (cell9 P Q T X Y Z) c := by
  have h := data ht
  have hg₁ : (N₀:ℝ)*H.g ≤ N₀ := mul_le_of_le_one_right (num tpos).le h.g1
  have hr₁ : (N₀:ℝ)*H.r ≤ Z.hi := (mul_le_mul_of_nonneg_left h.rq (num tpos).le).trans hq.2
  let g := projZ P X Y
  have hg : 0 ≤ g ∧ (g:ℝ) ≤ N₀*H.g :=
    ⟨(projection tpos hz ha hb hg₁).1,(projection tpos hz ha hb hg₁).2.1⟩
  have he : g ≤ N₀ := Int.cast_le.mp (hg.2.trans hg₁)
  let Q' := vCut D P Q X Y g
  obtain ⟨hv',sv⟩ : rayIn N₀ Q' H.v ∧ raySub Q Q' := v_cut ht hz hv ha hb hg.2
  let S : Stage := ⟨⟨D,P,Q',X,Y,g⟩,Z,projV Q' X Y Z⟩
  have hs : S.Valid H :=
    ⟨⟨ht,hz,hv',ha,hb,ha',hb',hg⟩,hq,hl,(projection tpos hv' ha hb hr₁).2.1⟩
  have eq : advance D P Q T X Y Z = S.next T := by
    change (do
      guard (g ≤ N₀)
      guard (rayOK Q')
      S.next T) = _
    simp only [guard,he,ray_ok hv',↓reduceIte]
    rfl
  obtain ⟨c,hc,hi,hsub⟩ := hs.survives hx hn
  have h₀ := in9 (H := H) hz hv' hx ha hb hq
  exact ⟨c,eq.trans hc,hi,sub_trans (induced h₀ (sub9 (raySub.refl _) sv (raySub.refl _)
      (sub.refl _) (sub.refl _) (sub.refl _))) hsub⟩

