module

public import PeakReview.Proofs.Adjacent

/-! Track inequalities on the clipped base and their signs at the sum of its vertices. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

open Poly

variable {z : SecKey} {w : SectionData} {b : SecBase} {i : Fin 2}
  {p q u : Vec 5} {C D : DomainCell 5} {L K : List LF} {f g lo hi : LF} {r : RowRange}

def inside (C : DomainCell 5) (y : Vec 5) := feasible C.planes y ∧ 0 ≤ y 4
def within (C D : DomainCell 5) := ∀ ⦃y⦄, inside C y → inside D y
def holds (C : DomainCell 5) (f g : LF) := ∀ ⦃y⦄, inside C y → form f y ≤ form g y

theorem within.trans {E : DomainCell 5} (h : within C D) (h' : within D E) :
    within C E := fun _ hy => h' (h hy)

theorem holds.mono (h : holds C f g) (h' : within D C) :
    holds D f g := fun _ hy => h (h' hy)

theorem holds.refl (C : DomainCell 5) (f : LF) : holds C f f := fun _ _ => le_rfl

structure BaseCell (p q : Vec 5) (C : DomainCell 5) : Prop extends Preserves 4 p q C where
  height : 0 < q 4
  last : 0 ≤ p 4

def center (C : DomainCell 5) := realVec (C.verts.foldl (· + ·) 0)

theorem center_sum (C : DomainCell 5) (f : LF) :
    form f (center C) = (C.verts.map fun v => form f (realVec v)).sum := by
  rw [center,←List.sum_eq_foldl]
  generalize C.verts = L
  induction L with
  | nil => simp [real_zero]
  | cons v L ih => rw [List.sum_cons,Poly.plus,map_add,ih,List.map_cons,List.sum_cons]

namespace BaseCell

variable (h : BaseCell p q C)
include h

theorem here : inside C p := ⟨h.point,h.last⟩
theorem there : inside C q := ⟨h.witness,h.height.le⟩
theorem vertex {v} (hv : v ∈ C.verts) : inside C (realVec v) :=
  ⟨h.solid.admissible v hv,(h.solid.height hv).le⟩

theorem below (ha : ∀ v ∈ C.verts, 0 ≤ form f (realVec v)) {y : Vec 5} (hy : inside C y) :
    0 ≤ form f y := by
  have he := (h.solid.covers hy.1 hy.2).nonpos (f := 0-f) (by
    intro v hv;rw [form_sub,zero_form];exact sub_nonpos.mpr (ha v hv))
  rw [form_sub,zero_form] at he
  exact sub_nonpos.mp he

theorem center_le (hf : holds C f g) : form f (center C) ≤ form g (center C) := by
  rw [center_sum,center_sum]
  exact List.sum_le_sum (fun _ hv => hf (h.vertex hv))

theorem center_lt (hf : holds C f g) (hq : form f q < form g q) :
    form f (center C) < form g (center C) := by
  by_contra! hn
  have h₀ : form (g-f) (center C) ≤ 0 := by rw [form_sub];exact sub_nonpos.mpr hn
  rw [center_sum] at h₀
  apply hq.not_ge
  have he := (h.solid.covers h.witness h.height.le).nonpos (f := g-f) (by
    intro v hv
    refine le_trans ?_ h₀
    apply List.single_le_sum
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      rw [form_sub];exact sub_nonneg.mpr (hf (h.vertex hv))
    exact List.mem_map.mpr ⟨v,hv,rfl⟩)
  rw [form_sub] at he
  exact sub_nonpos.mp he

theorem cut (hp : form f p ≤ form g p) (hq : f ≠ g → form f q < form g q) :
    ∃ D, clipCell C (g-f) = some D ∧ BaseCell p q D ∧ within D C ∧ holds D f g := by
  have hf : g-f ≠ 0 → 0 < form (g-f) q := by
    intro hn
    rw [form_sub]
    exact sub_pos.mpr (hq (fun e => hn (sub_eq_zero.mpr e.symm)))
  obtain ⟨D,he,hD⟩ := h.toPreserves.next h.height.le
    (show 0 ≤ form (g-f) p from by rw [form_sub];exact sub_nonneg.mpr hp) hf
  refine ⟨D,he,⟨hD,h.height,h.last⟩,?_⟩
  dsimp only [clipCell] at he
  split at he
  · next hz =>
    obtain rfl := Option.some.inj he
    refine ⟨fun _ hy => hy,fun y hy => ?_⟩
    have ht : 0 ≤ form (g-f) y := h.below (by
      intro v hv
      rw [at_vertex]
      exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hz v hv)) hy
    rw [form_sub] at ht
    exact sub_nonneg.mp ht
  split at he
  · contradiction
  obtain rfl := Option.some.inj he
  constructor
  · exact fun _ hy => ⟨(feasible_append.mp hy.1).1,hy.2⟩
  intro y hy
  have ht := (feasible_append.mp hy.1).2
  rw [form_sub] at ht
  exact sub_nonneg.mp ht

theorem ordered (hk : Refines K p q) (hf : f ∈ K) (hg : g ∈ K) (hl : form f q ≤ form g q) :
    ∃ D, clipCell C (g-f) = some D ∧ BaseCell p q D ∧ within D C ∧ holds D f g :=
  h.cut (hk.weaken hf hg hl) (fun hn => hl.lt_of_ne (fun he => hn (hk.unique _ hf _ hg he)))

