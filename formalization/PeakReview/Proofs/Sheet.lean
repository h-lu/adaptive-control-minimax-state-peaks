module

public import PeakReview.Proofs.FirstReflection

/-! A single centered transition and the two reflections allowed by its prediction interval. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Reflect

variable {q v e f : Point} {X Y m l r k α β g h : ℝ}

variable {S T U : Set Point} {M : Plant 2} {w o : Point}

structure Sheet (S T : Set Point) (z : Point) (X : ℝ) : Prop where
  compact : IsCompact S
  convex : Convex ℝ S
  prior : T ⊆ S
  strip : ∀ p ∈ T, |X + mid (evals S z) - p ⬝ᵥ z| ≤ 1

def inside (M : Plant 2) (S : Set Point) (o : Point) :=
  ∀ p ∈ S, ∃ a ∈ box 2 1, p = o+a ᵥ* M

theorem along (hs : Convex ℝ S) (hp : p+d ∈ S) (hm : p-d ∈ S) (hb : |β| ≤ 1) :
    p-β • d ∈ S := by
  rw [abs_le] at hb
  rw [show p-β • d = ((1-β)/2) • (p+d) + ((1+β)/2) • (p-d) by module]
  exact hs hp hm (by linarith) (by linarith) (by ring)

theorem center_mem (hs : Convex ℝ S) (hp : p+d ∈ S) (hm : p-d ∈ S) : p ∈ S := by
  simpa only [zero_smul,sub_zero] using along hs hp hm (by simp : |(0:ℝ)| ≤ 1)

theorem reflect_mem (hc : IsCompact S) (hs : Convex ℝ S) (hp : p ∈ S) (z : Point) :
    ∃ u ∈ S, u ⬝ᵥ z = 2*mid (evals S z) - p ⬝ᵥ z := by
  change _ ∈ evals S z
  apply (Set.ext_iff.mp (eval_interval ⟨p,hp⟩ hc hs z) _).mpr
  rw [Set.mem_Icc,mid]
  obtain ⟨hl,hu⟩ := eval_bounds hc hp z
  constructor <;> linarith

theorem Sheet.pair (h : Sheet S T z X) (hp : p+d ∈ T) (hm : p-d ∈ T) :
    |X+mid (evals S z)-p ⬝ᵥ z|+|d ⬝ᵥ z| ≤ 1 := by
  have hp' := h.strip _ hp
  have hm' := h.strip _ hm
  rw [add_dotProduct,←sub_sub] at hp'
  rw [sub_dotProduct,sub_sub_eq_add_sub,add_sub_right_comm] at hm'
  exact abs_pair.mp ⟨hm',hp'⟩

theorem Sheet.center (h : Sheet S T z X) (hb : inside M S o) (hp : p ∈ S)
    (he : p = o+u ᵥ* M) :
    |2*(mid (evals S z)-o ⬝ᵥ z) - u ⬝ᵥ (M *ᵥ z)| ≤ width (M *ᵥ z) := by
  obtain ⟨a,ha,ha'⟩ := reflect_mem h.compact h.convex hp z
  obtain ⟨v,hv,hv'⟩ := hb a ha
  rw [hv',he,add_dotProduct,add_dotProduct,←dotProduct_mulVec,←dotProduct_mulVec] at ha'
  rw [show 2*(mid (evals S z)-o ⬝ᵥ z) - u ⬝ᵥ M *ᵥ z = v ⬝ᵥ M *ᵥ z by linarith]
  simpa only [width,one_mul,show other 0=1 from rfl] using box_dot hv 0 (M *ᵥ z)

theorem Sheet.first_pair (h : Sheet S T z X) (hb : inside M S o)
    (hp : p+d ∈ T) (hm : p-d ∈ T) (hu : u ∈ T) :
    ∃ p' d' u', p = o+p' ᵥ* M ∧ d = d' ᵥ* M ∧ u = o+u' ᵥ* M ∧
      Trial p' d' u' (M *ᵥ z) X (mid (evals S z)-o ⬝ᵥ z) := by
  obtain ⟨a,ha,ha'⟩ := hb _ (h.prior hp)
  obtain ⟨b,hb₁,hb'⟩ := hb _ (h.prior hm)
  obtain ⟨u',hu',he⟩ := hb _ (h.prior hu)
  let p' := (1/2 : ℝ) • (a+b)
  let d' := (1/2 : ℝ) • (a-b)
  have hep : p = o+p' ᵥ* M := by
    unfold p'
    rw [smul_vecMul,add_vecMul]
    rw [show a ᵥ* M = p+d-o by rw [ha',add_sub_cancel_left],
      show b ᵥ* M = p-d-o by rw [hb',add_sub_cancel_left]]
    module
  have hed : d = d' ᵥ* M := by
    unfold d'
    rw [smul_vecMul,sub_vecMul]
    rw [show a ᵥ* M = p+d-o by rw [ha',add_sub_cancel_left],
      show b ᵥ* M = p-d-o by rw [hb',add_sub_cancel_left]]
    module
  refine ⟨p',d',u',hep,hed,he,?_,?_,hu',?_,?_,?_⟩
  · rwa [show p'+d'=a by unfold p' d';module]
  · rwa [show p'-d'=b by unfold p' d';module]
  · have ht := h.pair hp hm
    rw [hep,hed,add_dotProduct,←dotProduct_mulVec,←dotProduct_mulVec] at ht
    rwa [show X + (mid (evals S z)-o ⬝ᵥ z)-p' ⬝ᵥ M *ᵥ z =
      X+mid (evals S z)-(o ⬝ᵥ z+p' ⬝ᵥ M *ᵥ z) by ring]
  · have ht := h.strip _ hu
    rw [he,add_dotProduct,←dotProduct_mulVec] at ht
    rwa [show X + (mid (evals S z)-o ⬝ᵥ z)-u' ⬝ᵥ M *ᵥ z =
      X+mid (evals S z)-(o ⬝ᵥ z+u' ⬝ᵥ M *ᵥ z) by ring]
  intro β hβ
  exact h.center hb (along h.convex (h.prior hp) (h.prior hm) hβ)
    (by rw [hep,hed,sub_vecMul,smul_vecMul β];abel)

