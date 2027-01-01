module

public import PeakReview.PlanarProof.MiddleSheets

/-! Keep the exact link between the two uses of the last direction.
Multiplication of the two radius estimates by X is legitimate because
X is nonnegative. No lower bound for an individual component is used. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Middle
open Mesh Mesh.Dual Mesh.Dual.Directions Mesh.Normal Quad
local infixl:71 " ⋄ " => Quad.prod

def coupling : List Quad :=
  equation (X ⋄ x₁-Directions.V ⋄ x) ++ equation (X ⋄ y₁-Directions.V ⋄ y) ++
  equation (t ⋄ Q-q ⋄ Directions.V)

def marginal (k p j : Lin) : List Quad :=
  [slack (o+Directions.V-j),
   X ⋄ (1025 • o+1024 • (Directions.V-2 • k))-1024 • (Directions.V ⋄ p)]

def strong (c : Case) : Sheet :=
  {sheet c with rows := (sheet c).rows ++ coupling ++ marginal Directions.H x x₁ ++ marginal J y y₁}

variable {i : Fin 32} {c u : Cell 9} {l : Mesh.E7.Last}

theorem coupling_ok (hc : Small i c u l) : Satisfies (point i c l) coupling := by
  have hv := hc.viewV.pos
  have hx := hc.viewX.pos
  simp only [coupling,okMore,okEq,q_sub,Quad.val,l_sub,Directions.Q,x₁,y₁,y,o,x,
    Directions.V,q,X,t,Lin.val,Nat.reduceMod,point,xdir,ratioV,ratioX]
  refine ⟨⟨?_,?_⟩,?_⟩
  all_goals field_simp
  all_goals unfold xlen at *
  all_goals ring

theorem marginal_ok {e : Dual.Point} {k p j : Lin} (hp : Proper e)
    (hk : 0 ≤ k.val e)
    (hl : 0 ≤ (slack (o-(j-Directions.V+2 • k))).val e)
    (he : (X ⋄ j-Directions.V ⋄ p).val e = 0) :
    Satisfies e (marginal k p j) := by
  have hx : 0 ≤ X.val e := hp.nonneg 20
  have ho : o.val e = 1 := hp.one
  simp only [marginal,okCons,okNil,and_true,slack,pad,q_sub,q_smul,Quad.val,l_sub,l_add,l_smul,
    Nat.cast_one,Nat.cast_ofNat,ho] at hl he ⊢
  constructor
  · linarith only [hk,hl]
  linarith only [he,mul_nonneg hx hl]

theorem strong_entry (hc : Small i c u l) :
    Satisfies (point i c l) (strong (scenario i c)).rows := by
  have hp := proper_of_extent hc.start_bounds
  have he := coupling_ok hc
  simp only [coupling,okMore,okEq] at he
  simp only [strong,okMore]
  exact ⟨⟨⟨(entry hc).2,coupling_ok hc⟩,
    marginal_ok hp (hp.nonneg 14) ((okCons.mp hc.slabR).1) he.1.1⟩,
    marginal_ok hp (hp.nonneg 15) ((okCons.mp hc.slabS).1) he.1.2⟩

def StrongCovered (i : Fin 32) :=
  ∀ j : Fin 64, allowed (config i.val j.val) → (strong (config i.val j.val)).Closed

theorem strong_clear (hm : middle i) (h : StrongCovered i) : Depth.clear i 250 := by
  intro c hc hw
  cases he : termContract i c with
  | none => rfl
  | some u =>
    obtain ⟨l,hl⟩ := Depth.live he
    have hh : Small i c u l := ⟨⟨hl,hm,hc⟩,hw⟩
    obtain ⟨j,hj⟩ := specified i.val (zdir c) (vdir c) (xdir c)
    have hf := h j
    rw [hj] at hf
    have hf₁ : (strong (scenario i c)).Fits (point i c l) := fun j hj => (entry hh).1 j hj
    have hf₂ : ∀ j : Fin 32, (strong (scenario i c)).hi j.val ≤ 5*scale := fun j => max_hi (scenario i c) j
    exact ((hf (allowed_which ..)).reject (proper_of_extent hh.start_bounds)
      hf₁ hf₂ (strong_entry hh)).elim

end StatePeaks.Proof.PlanarProof.Middle
