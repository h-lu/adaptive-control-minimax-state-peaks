module

public import PeakReview.Proofs.GridAxis

/-! Box and central-slab caps from the support inequalities. -/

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

def rect (N A B : ℤ) (P : Ray) : ZI :=
  ⟨(A*P.x.lo+B*P.y.lo)/N,roundUp (A*P.x.hi+B*P.y.hi) N⟩

theorem rect_bounds (hn : 0 < N) (hv : rayIn N P v) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    holdsI N (rect N A B P) (A/N*|v 0|+B/N*|v 1|) := by
  have he : (N:ℝ)*(A/N*|v 0|+B/N*|v 1|)*N = A*(N*|v 0|)+B*(N*|v 1|) := by
    have h₀ := (num hn).ne'
    field_simp
  constructor
  · apply floor hn
    rw [he,Int.cast_add,Int.cast_mul,Int.cast_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hv.2.1.2.1 (nonneg ha))
      (mul_le_mul_of_nonneg_left hv.2.2.2.1 (nonneg hb))
  apply ceil hn
  rw [he,Int.cast_add,Int.cast_mul,Int.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hv.2.1.2.2 (nonneg ha))
    (mul_le_mul_of_nonneg_left hv.2.2.2.2 (nonneg hb))

theorem central_axis {i : Fin 2} (hn : 0 < N) (hd : 0 < d)
    (hx : magIn N X |v i|) (hy : magIn N Y |z i|) (he : 0 ≤ E) (hb : 0 ≤ B)
    (ht : magIn (N*d) Z |cross v z|) (hh : |f (other i)| ≤ B/N)
    (hf : |f ⬝ᵥ z-0| ≤ E/N) (hw : (N:ℝ)*|f ⬝ᵥ v| ≤ m) :
    (N:ℝ)*|f ⬝ᵥ v| ≤ ((if 0 < Y.lo then
      min m (roundUp (E*X.hi*d+B*Z.hi) (d*Y.lo)) else m : ℤ):ℝ) := by
  split
  · next hl =>
    rw [Int.cast_min]
    refine le_min hw (ceil (mul_pos hd hl) ?_)
    simp only [Int.cast_mul,Int.cast_add]
    have hm := Slab.measured hh hf v
    rw [zero_mul,sub_zero,abs_mul] at hm
    have h₀ := num hn
    calc
      _ ≤ (N:ℝ)*|f ⬝ᵥ v| *(d*(N*|z i|)) := by gcongr;exact hy.2.1
      _ = (|f ⬝ᵥ v| *|z i|)*(N*N*d) := by ring
      _ ≤ (B/N*|cross v z| + E/N*|v i|)*(N*N*d) := by gcongr
      _ = E*(N*|v i|)*d + B*(((N*d:ℤ):ℝ)*|cross v z|) := by
        rw [Int.cast_mul]
        field_simp;ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx.2.2 (nonneg he)) (num hd).le)
        (mul_le_mul_of_nonneg_left ht.2.2 (nonneg hb))
  exact hw

theorem central (hn : 0 < N) (hd : 0 < d) (hv : rayIn N P v) (hz : rayIn N Q z)
    (he : 0 ≤ E) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : magIn (N*d) Z |cross v z|) :
    (N:ℝ)*supportAt v z 0 (A/N) (B/N) (E/N) ≤ slabBound N d P Q Z.hi E A B := by
  have h₀ : (0:Point) ∈ sliced z 0 (A/N) (B/N) (E/N) := by
    simp only [sliced,Set.mem_ofPred_eq,Pi.zero_apply,abs_zero,zero_dotProduct,sub_zero]
    exact ⟨div_nonneg (nonneg ha) (num hn).le,div_nonneg (nonneg hb) (num hn).le,
      div_nonneg (nonneg he) (num hn).le⟩
  rw [mul_comm,←le_div_iff₀ (num hn)]
  unfold supportAt
  refine csSup_le ?_ ?_
  · exact ⟨_,0,h₀,rfl⟩
  rintro _ ⟨f,hf,rfl⟩
  rw [le_div_iff₀ (num hn),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (num hn).le) ?_
  have hw := (mul_le_mul_of_nonneg_left (Slab.box_bound hf.1 hf.2.1 v) (num hn).le).trans
    (rect_bounds hn hv ha hb).2
  exact central_axis (i := 1) hn hd hv.2.2 hz.2.2 he ha ht hf.1 hf.2.2
    (central_axis (i := 0) hn hd hv.2.1 hz.2.1 he hb ht hf.2.1 hf.2.2 hw)

