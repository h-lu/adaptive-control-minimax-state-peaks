module

public import PeakReview.PlanarProof.RealRays

/-! Bounds on a normalized support and on the average of the two signed
supports. Elimination is multiplication by a magnitude and is valid when
that magnitude vanishes. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.RealRay
open Plane Mesh.Normal

variable {L z f : Point} {A B C e x y a b F G : ℝ} {s t : Bool}

structure SlabCost (x y D F A B e : ℝ) : Prop where
  price : F ≤ A*x+B*(1-x)
  left : F*y ≤ B*D+e*x
  right : F*(1-y) ≤ A*D+e*(1-x)

theorem zero_price (h : (sliced z 0 A B e).Nonempty) (hz : Unit z t b y)
    (hv : Unit L s a x) (hf : F ≤ supportAt L z 0 A B e) :
    SlabCost x y (gap (s == t) x y) (a*F) A B (b*e) := by
  obtain ⟨f,hm,he⟩ := (Slab.cap_attained h L).1
  change f ⬝ᵥ L = _ at he
  rw [←he] at hf
  have h₀ := hf.trans ((le_abs_self _).trans (Slab.box_bound hm.1 hm.2.1 L))
  have h₁ := Slab.measured (i := 0) hm.2.1 hm.2.2 L
  have h₂ := Slab.measured (i := 1) hm.1 hm.2.2 L
  simp only [zero_mul,sub_zero,abs_mul] at h₁ h₂
  have hl := (mul_le_mul_of_nonneg_right (hf.trans (le_abs_self _)) (abs_nonneg _)).trans h₁
  have hr := (mul_le_mul_of_nonneg_right (hf.trans (le_abs_self _)) (abs_nonneg _)).trans h₂
  rw [← hv.cross_eq hz]
  constructor
  · rw [← hv.snd,← hv.fst]
    linarith only [mul_le_mul_of_nonneg_left h₀ hv.pos.le]
  · rw [← hv.fst,← hz.fst]
    linarith only [mul_le_mul_of_nonneg_left hl (mul_pos hv.pos hz.pos).le]
  · rw [← hv.snd,← hz.snd]
    linarith only [mul_le_mul_of_nonneg_left hr (mul_pos hv.pos hz.pos).le]

theorem zero_mem (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 0 ≤ e) :
    (sliced z 0 A B e).Nonempty := by
  refine ⟨0,?_⟩
  simpa only [sliced,Set.mem_ofPred_eq,Pi.zero_apply,abs_zero,zero_dotProduct,sub_zero]
    using And.intro ha (And.intro hb he)

theorem raw_price (h : (sliced z C 1 1 1).Nonempty) (L : Point) :
    supportAt L z C 1 1 1 ≤ oneNorm L := by
  obtain ⟨f,hf,he⟩ := (Slab.cap_attained h L).1
  rw [←he,oneNorm]
  simpa only [one_mul] using (le_abs_self _).trans (Slab.box_bound hf.1 hf.2.1 L)

theorem raw_axis (h : (sliced z C 1 1 1).Nonempty) (L : Point) (i : Fin 2) :
    supportAt L z C 1 1 1 * |z i| ≤ |cross L z| +|L i| +C*(L i * sign (z i)) := by
  obtain ⟨f,hf,he⟩ := (Slab.cap_attained h L).1
  rw [←he]
  have hc : |f (other i)| ≤ 1 := by
    fin_cases i
    · exact hf.2.1
    exact hf.1
  have hu := Slab.measured hc hf.2.2 L
  rw [Slab.abs_index,abs_le] at hu
  linarith only [hu.2]

theorem mean_axis (h : (sliced z C 1 1 1).Nonempty) (L : Point) (i : Fin 2) :
    (2*measuredRad L z C-oneNorm L)* |z i| ≤ |cross L z| +(1-C)* |L i| := by
  have h' := Mesh.opposite_of h
  have hv : |L i*sign (z i)| = |L i| := by
    unfold sign
    split <;> simp
  unfold measuredRad
  rcases (abs_eq (abs_nonneg _)).mp hv with k|k
  · have hh := raw_axis h' L i
    rw [k] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right (raw_price h L) (abs_nonneg (z i))]
  have hh := raw_axis h L i
  rw [k] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (raw_price h' L) (abs_nonneg (z i))]

theorem one_sided (h : (sliced z C 1 1 1).Nonempty) (hz : Unit z t b y)
    (hv : Unit L s a x) (hf : F ≤ measuredRad L z C) :
    (2*(a*F)-1)*y ≤ gap (s == t) x y+(b-b*C)*x ∧
    (2*(a*F)-1)*(1-y) ≤ gap (s == t) x y+(b-b*C)*(1-x) := by
  have hx (i : Fin 2) :
      (2*(a*F)-1)*(b* |z i|) ≤ a*b* |cross L z| +(b-b*C)*(a* |L i|) := by
    have ht : (2*F-oneNorm L)* |z i| ≤ |cross L z| +(1-C)* |L i| :=
      (mul_le_mul_of_nonneg_right (by linarith only [hf]) (abs_nonneg _)).trans (mean_axis h L i)
    conv => lhs; rw [← hv.sum]
    linarith only [mul_le_mul_of_nonneg_left ht (mul_pos hv.pos hz.pos).le]
  simpa only [hv.fst,hv.snd,hz.fst,hz.snd,hv.cross_eq hz] using And.intro (hx 0) (hx 1)

end StatePeaks.Proof.PlanarProof.RealRay
