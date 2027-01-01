module

public import PeakReview.PlanarProof.Sheet
public import PeakReview.Proofs.MixedLocal
public import PeakReview.Proofs.TerminalEntry

/-! Directions of real vectors with a positive sum of magnitudes.  A
zero component is allowed on either ray. No argument divides by it. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.RealRay
open Plane
open Mesh.Normal (gap)

def front (u : Point) (s : Bool) : Point :=
  ![|u 0|, if s then |u 1| else -|u 1|]

theorem motion {u : Point} {s : Bool} (h : onRay s u) :
    u = front u s ∨ u = -front u s := h

structure Unit (u : Point) (s : Bool) (a z : ℝ) : Prop where
  ray : onRay s u
  pos : 0 < a
  sum : a * oneNorm u = 1
  fst : a * |u 0| = z

variable {u v : Point} {s t : Bool} {a b x y c d : ℝ}

theorem unit (hs : onRay s u) (h : 0 < oneNorm u) :
    Unit u s (oneNorm u)⁻¹ ((oneNorm u)⁻¹ * |u 0|) :=
  ⟨hs,inv_pos.mpr h,inv_mul_cancel₀ h.ne',rfl⟩

namespace Unit
variable (h : Unit u s a x)
include h

theorem snd : a * |u 1| = 1-x := by
  have he := h.sum
  rw [oneNorm,mul_add,h.fst] at he
  linarith

theorem lo : 0 ≤ x := h.fst ▸ mul_nonneg h.pos.le (abs_nonneg _)

theorem hi : x ≤ 1 :=
  sub_nonneg.mp (h.snd ▸ mul_nonneg h.pos.le (abs_nonneg _))

theorem project (c d : ℝ) :
    a * |planePair c d ⬝ᵥ u| = |c*x - (bif s then d*(1-x) else -(d*(1-x)))| := by
  have he : |planePair c d ⬝ᵥ u| = |planePair c d ⬝ᵥ front u s| := by
    rcases motion h.ray with he|he
    · conv => lhs; rw [he]
    conv => lhs; rw [he,dotProduct_neg,abs_neg]
  rw [he,←abs_of_pos h.pos,← abs_mul,←h.snd,←h.fst]
  apply congrArg (fun y : ℝ => |y|)
  cases s <;> simp [front,planePair,dotProduct,Fin.sum_univ_two] <;> ring

theorem cross_eq (h' : Unit v t b y) :
    a*b*|cross u v| = gap (s == t) x y := by
  have he : |cross u v| = |cross (front u s) (front v t)| := by
    rcases motion h.ray with ha|ha <;> rcases motion h'.ray with hb|hb
    all_goals conv => lhs; rw [ha,hb]
    all_goals simp [cross,sub_eq_add_neg,add_comm]
    all_goals apply abs_eq_abs.mpr; right; ring
  have hp := mul_pos h.pos h'.pos
  rw [he,← abs_of_pos hp,←abs_mul]
  have hxy : 0 ≤ x*(1-y)+(1-x)*y :=
    add_nonneg (mul_nonneg h.lo (sub_nonneg.mpr h'.hi)) (mul_nonneg (sub_nonneg.mpr h.hi) h'.lo)
  have hh := h.snd
  have hj := h'.snd
  have h₀ := h.fst
  have h₁ := h'.fst
  have hl : a*b*(|u 0| * |v 1|) = x*(1-y) := by rw [← h₀,← hj];ring
  have hr : a*b*(|u 1| * |v 0|) = y*(1-x) := by rw [← h₁,← hh];ring
  have hun : 0 ≤ x + y - 2*x*y := by linarith
  cases s <;> cases t <;> simp [front,cross,gap,mul_sub,mul_add,hl,hr]
  all_goals first
    | (apply abs_eq_abs.mpr;first | left;linarith | right;linarith)
    | (apply (abs_eq hun).mpr;first | left;linarith | right;linarith)

end Unit
end StatePeaks.Proof.PlanarProof.RealRay
