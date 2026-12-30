module

public import PeakReview.Proofs.MixedFinish

/-! Projection contraction followed by the mixed support tests. -/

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

variable {p : Mix} {D : ℕ} {i : Fin 12} {c₀ : Cell 6}

namespace E4

local notation "N₀" => mScale

theorem forward_ok (hp : mixDomain D p) (hn : ¬mixGoal p)
    (hz : rayIn N₀ P p.z) (hv : rayIn N₀ Q p.v) (ha : magIn N₀ X p.a) (hb : magIn N₀ Y p.b)
    (ha' : X.hi ≤ N₀) (hb' : Y.hi ≤ N₀) (hq : 0 ≤ k ∧ (k:ℝ) ≤ N₀*p.q) :
    ∃ T, forward D P Q X Y k = some (cell6 P T X Y) ∧ rayIn N₀ T p.v ∧ raySub Q T := by
  let G := projectionI N₀ X Y P N₀
  let R := projectionI N₀ X Y Q (3*N₀/4)
  have hg : magIn N₀ G (gainZ p) := projection mpos hz ha hb (gainZ_hi hp)
  have hr : magIn N₀ R (gainV p) := projection mpos hv ha hb (gainV_hi hp)
  have hg' : G.hi ≤ N₀ := min_le_left ..
  have h₀ : G.lo ≤ N₀ ∧ R.lo ≤ 3*N₀/4 :=
    ⟨(bounds hg.2).trans hg',(bounds hr.2).trans (min_le_left ..)⟩
  have ⟨h₁,h₂,_,_,_,_,_,hx,hy,_⟩ := hp
  let cap := N₀+roundUp ((N₀-X.lo)*P.x.hi+(N₀-Y.lo)*P.y.hi) N₀-G.lo
  let T : Ray := ⟨capI Q.x cap,capI Q.y (N₀+P.x.hi+P.y.hi),Q.pos⟩
  have ht : rayIn N₀ T p.v ∧ raySub Q T := ray_cap hv
    (first_up mpos hz h₁.2 h₂.2 ha.2.1 hb.2.1 hg.2.1 hx) (box_up mpos hz hy)
  let W : Stage := ⟨D,P,T,X,Y,G,R,k⟩
  have hu : W.Valid p := ⟨hp,hz,ht.1,ha,hb,ha',hb',hg,hg',hr,hq⟩
  refine ⟨T,?_,ht⟩
  change (do
    guard (G.lo ≤ N₀ ∧ R.lo ≤ 3*N₀/4)
    guard (rayOK T)
    W.finish) = some W.cell
  simp only [guard,h₀,ray_ok ht.1,↓reduceIte,hu.survives hn]
  rfl

theorem start_ok (hp : mixDomain D p) (hn : ¬mixGoal p)
    (hz : rayIn N₀ P p.z) (hv : rayIn N₀ Q p.v) (ha : magIn N₀ X p.a) (hb : magIn N₀ Y p.b)
    (ha' : X.hi ≤ N₀) (hb' : Y.hi ≤ N₀) :
    ∃ c, start D P Q X Y = some c ∧ inCell N₀ c (mixCoords p) ∧ subcell (cell6 P Q X Y) c := by
  obtain ⟨hz,sz,hv,sv⟩ := start_bounds hp hz hv
  obtain ⟨z,a,b,ez,hz',ha,hb,sz',sa,sb⟩ := contract mpos hz ha hb (gainZ_hi hp)
  obtain ⟨v,a',b',ev,hv',ha,hb,sv',sa',sb'⟩ := contract mpos hv ha hb (gainV_hi hp)
  have sA := sa.trans sa'
  have sB := sb.trans sb'
  obtain ⟨t,et,ht,st⟩ := forward_ok hp hn hz' hv' ha hb (sA.2.trans ha') (sB.2.trans hb')
    (start_q hp hv)
  have hi := in6 (p := p) hz' ht ha hb
  refine ⟨_,?_,hi,induced hi (sub6 (sz.trans sz') ((sv.trans sv').trans st) sA sB)⟩
  simp only [start,guard,ray_ok hz,ray_ok hv,Bool.and_self,↓reduceIte,ez,ev,et,
    Option.bind_eq_bind,Option.pure_def,Option.bind]

