module

public import PeakReview.Proofs.LastLine

/-! A strict violation retains the last three inequalities and survives the reverse pass. -/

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

namespace Last.Valid
variable {U : Last} (h : U.Valid H)
include h

theorem rejected (hn : ¬termGoal H) (hf : (N₀:ℝ)*H.F ≤ m) (hg : (N₀:ℝ)*H.G ≤ g) :
    U.test m g = false := by
  by_contra ht
  have he : U.test m g = true := Bool.eq_true_of_not_eq_false ht
  exact hn (termAcceptance _ _ h.base.domain _ _ _ _ _ _ h.base.ha h.base.hb h.base.ha'
    h.base.hb' hf hg h.hs ((by decide : (0:ℤ) ≤ N₀/4).trans h.stage.lo) h.stage.q.1 he)

theorem finish_eq (hn : ¬termGoal H) : U.finish = U.backward := by
  simp only [finish,guard,h.guard_last,ok h.det_z.1,ok h.det_v.1,
    h.rejected hn h.first_f h.first_g,h.rejected hn h.second_f h.second_g,
    h.rejected hn h.second_f h.final_g,h.rejected hn h.final_f h.final_g,
    Bool.and_self,Bool.not_false,↓reduceIte]
  rfl

theorem survives (hn : ¬termGoal H) :
    ∃ c, U.finish = some c ∧ inCell N₀ c (termCoords H) ∧
      subcell (cell9 U.S.w.z U.S.w.v U.x U.S.w.a U.S.w.b U.S.q) c := by
  rw [h.finish_eq hn]
  exact Mesh.reverse _ _ h.base.domain hn _ _ _ _ _ _ _ _ _ _ _ _
    h.base.hz h.base.hv h.hx h.base.ha h.base.hb h.base.ha' h.base.hb'
    h.stage.q h.stage.lo h.hs h.stage.s_hi h.r_hi h.stage.g_hi h.final_f h.final_g

end Last.Valid

namespace Stage.Valid
variable {S : Stage} (h : S.Valid H)
include h

theorem final_valid (hx : rayIn N₀ P H.x) : (S.final P).Valid H :=
  ⟨h,hx,h.width₁_hi hx,h.width₂_hi hx,h.guard_x hx⟩

theorem next_eq (hx : rayIn N₀ P H.x) : S.next P = (S.final (S.capX P)).finish := by
  have hp : S.w.d=2 ∨ 0 ≤ S.one.vals.pairSum := h.one_valid.guard_pair
  simp only [Stage.next,guard,h.guard_v,ok h.saved.1,hp,ray_ok (h.cap_x hx).1,↓reduceIte]
  rfl

theorem survives (hx : rayIn N₀ P H.x) (hn : ¬termGoal H) :
    ∃ c, S.next P = some c ∧ inCell N₀ c (termCoords H) ∧
      subcell (cell9 S.w.z S.w.v P S.w.a S.w.b S.q) c := by
  obtain ⟨hc,sc⟩ := h.cap_x hx
  rw [h.next_eq hx]
  obtain ⟨c,he,hi,hs⟩ := (h.final_valid hc).survives hn
  have hv := in9 (H := H) h.base.hz h.base.hv hc h.base.ha h.base.hb h.q
  exact ⟨c,he,hi,sub_trans (induced hv (sub9 (raySub.refl _) (raySub.refl _) sc
    (sub.refl _) (sub.refl _) (sub.refl _))) hs⟩

