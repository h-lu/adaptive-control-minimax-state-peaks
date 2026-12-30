module

public import PeakReview.Proofs.Frame

/-! Moving entire compact convex row intervals to the new axes. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s a b c R q : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Rebase

open Blocks Store

variable {ε v f g : Point} {F H : Rows 2} {S T : Set Point} {r : Run} {k l t m : ℕ}

def rot (i : Fin 2) (ε : Point) (j : Fin 2) (p : Point) :=
  ε j • frame i ε p

def push (i : Fin 2) (ε : Point) (F : Rows 2) : Rows 2 :=
  fun j => rot i ε j '' F (perm i j)

theorem abs_rot (h : signs ε) (i j : Fin 2) (p : Point) (k) :
    |rot i ε j p k| = |p (perm i k)| := by
  rw [rot,Pi.smul_apply,smul_eq_mul,abs_mul,h j,one_mul,abs_at h]

theorem rot_dot (h : signs ε) (i j : Fin 2) (p x : Point) :
    rot i ε j p ⬝ᵥ frame i ε x = ε j*(p ⬝ᵥ x) := by
  rw [rot,smul_dotProduct,inner h];rfl

theorem onto (h : signs ε) (i j : Fin 2) (y : Point) :
    ∃ p, rot i ε j p = y := by
  obtain ⟨p,hp⟩ := inverse h i (ε j • y)
  exact ⟨p,by rw [rot,hp,smul_smul,signed_sq h,one_smul]⟩

theorem rot_box (h : signs ε) (i j : Fin 2) :
    rot i ε j p ∈ box 2 D ↔ p ∈ box 2 D := by
  constructor
  · exact fun hh k => by simpa only [abs_rot h,perm_twice] using hh (perm i k)
  exact fun hh k => (abs_rot h _ _ _ _).le.trans (hh _)

theorem push_good (h : signs ε) (i : Fin 2) (hf : good D F) : good D (push i ε F) := by
  intro j
  obtain ⟨hn,hc,hv,hb⟩ := hf (perm i j)
  refine ⟨hn.image _,hc.image ?_,?_,?_⟩
  · have hh : Continuous (frame i ε) := by
      rw [continuous_pi_iff]
      intro k
      simp only [frame_at];fun_prop
    exact (continuous_const (y := ε j)).smul hh
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ a b ha hb hab
    refine ⟨_,hv hp hq ha hb hab,?_⟩
    rw [rot,rot,rot,linear,smul_add,smul_comm (ε j) a,smul_comm (ε j) b]
  rintro _ ⟨p,hp,rfl⟩
  exact (rot_box h _ _).mpr (hb hp)

theorem push_eval (h : signs ε) (i j : Fin 2) (hn : S.Nonempty) (hc : IsCompact S) (x : Point) :
    mid (evals (rot i ε j '' S) (frame i ε x)) = ε j * mid (evals S x) ∧
    rad (evals (rot i ε j '' S) (frame i ε x)) = rad (evals S x) := by
  have he := affine_eval (a := ε j) (b := 0) (x := x) (y := frame i ε x) (e := rot i ε j) hn hc
    (fun _ => by rw [rot_dot h,add_zero])
  rwa [add_zero,h j,one_mul] at he

theorem push_single (h : signs ε) (i : Fin 2) (z v : Point) :
    push i ε (single z v) = single (frame i ε z) (frame i ε v) := by
  ext j p
  have hh (q : Point) : rot i ε j q ∈ single (frame i ε z) (frame i ε v) j ↔
      q ∈ single z v (perm i j) := by
    change (rot i ε j q ∈ box 2 1 ∧ |rot i ε j q ⬝ᵥ frame i ε z-frame i ε v j| ≤ 1) ↔ _
    rw [rot_box h,rot_dot h,frame_at,←mul_sub,abs_mul,h j,one_mul];rfl
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (hh q).mpr hq
  obtain ⟨q,rfl⟩ := onto h i j p
  exact fun hp => ⟨q,(hh q).mp hp,rfl⟩

