module
public import PeakReview.PlanarProof.SignedAxis

/-! Full signed support after normalization. Attainment gives exactly
the active face, and no coordinate that is zero is used as a divisor. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Observation
open Plane Mesh Mesh.Normal

variable {L z : Point} {s t : Bool} {a b x y c A B e d f : ℝ}

theorem quote (h : (sliced z c A B e).Nonempty)
    (hl : RealRay.Unit L s a x) (hz : RealRay.Unit z t b y)
    (h₀ : Aligned c d (z 0) (L 0)) (h₁ : Aligned c f (z 1) (L 1)) :
    Quote x y (gap (s == t) x y) (a*supportAt L z c A B e) A B (b*(e+d)) (b*(e+f)) := by
  obtain ⟨p,hp,hq⟩ := (Slab.cap_attained h L).1
  change p ⬝ᵥ L = _ at hq
  have hm := (le_abs_self _).trans (Slab.box_bound hp.1 hp.2.1 L)
  have hi := Slab.measured (i := 0) hp.2.1 hp.2.2 L
  have hj := Slab.measured (i := 1) hp.1 hp.2.2 L
  rw [h₀.identity,hq,abs_le] at hi
  rw [h₁.identity,hq,abs_le] at hj
  rw [hq] at hm
  rw [← hl.cross_eq hz,← hl.fst,← hz.fst]
  have hab := (mul_pos hl.pos hz.pos).le
  constructor
  all_goals try simp only [show 1-a* |L 0| = a* |L 1| from (by rw [hl.snd,hl.fst]),
    show 1-b* |z 0| = b* |z 1| from (by rw [hz.snd,hz.fst])]
  · linarith only [mul_le_mul_of_nonneg_left hm hl.pos.le]
  · linarith only [mul_le_mul_of_nonneg_left hi.2 hab]
  · linarith only [mul_le_mul_of_nonneg_left hj.2 hab]
  obtain ⟨ha,hb,he⟩ := Slab.caps_of hp
  rw [Slab.support_eq ha hb he h L]
  rcases axis_cases (e := e) (B := A)
      (M := axisSupport L z c e B (A* |L 0|+B* |L 1|) 0) 1 h₁ with H|⟨h',H⟩
  · rw [H]
    rcases axis_cases (e := e) (B := B) (M := A* |L 0|+B* |L 1|) 0 h₀ with K|⟨k,K⟩
    · left;rw [K];ring
    right;left
    exact ⟨mul_pos hz.pos (abs_pos.mpr k),by
      linarith only [congrArg (fun x => a*b*x) K]⟩
  right;right
  exact ⟨mul_pos hz.pos (abs_pos.mpr h'),by linarith only [congrArg (fun x => a*b*x) H]⟩

theorem sandwich (h : (sliced z c A B e).Nonempty) (L : Point)
    (ha : A ≤ 1) (hb : B ≤ 1) :
    -oneNorm L ≤ supportAt L z c A B e ∧ supportAt L z c A B e ≤ oneNorm L := by
  obtain ⟨p,hp,hq⟩ := (Slab.cap_attained h L).1
  rw [← hq]
  simpa only [oneNorm,one_mul] using abs_le.mp
    (Slab.box_bound (hp.1.trans ha) (hp.2.1.trans hb) L)

theorem full_above (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (sliced z c (1-a) (1-b) (1-|planePair a b ⬝ᵥ z|)).Nonempty) (L : Point) :
    supportAt L z c (1-a) (1-b) (1-|planePair a b ⬝ᵥ z|) +
      |planePair a b ⬝ᵥ L| ≤ supportAt L z c 1 1 1 := by
  obtain ⟨p,hp,hq⟩ := (Slab.cap_attained h L).1
  change p ⬝ᵥ L = _ at hq
  have ht : |p 0| + |planePair a b 0| ≤ 1 := by rw [Slab.dir_first ha];linarith only [hp.1]
  have hu : |p 1| + |planePair a b 1| ≤ 1 := by rw [Slab.dir_other _ hb];linarith only [hp.2.1]
  have hw : |p ⬝ᵥ z-c| + |planePair a b ⬝ᵥ z| ≤ 1 := by linarith only [hp.2.2]
  have plus : p + planePair a b ∈ sliced z c 1 1 1 := by
    refine ⟨(abs_add_le _ _).trans ht,(abs_add_le _ _).trans hu,?_⟩
    rw [add_dotProduct,add_sub_right_comm]
    exact (abs_add_le _ _).trans hw
  have minus : p - planePair a b ∈ sliced z c 1 1 1 := by
    refine ⟨(abs_sub _ _).trans ht,(abs_sub _ _).trans hu,?_⟩
    rw [sub_dotProduct,sub_right_comm]
    exact (abs_sub _ _).trans hw
  have hu₁ := Slab.support plus L
  have hu₂ := Slab.support minus L
  rw [add_dotProduct,hq] at hu₁
  rw [sub_dotProduct,hq] at hu₂
  rcases le_total 0 (planePair a b ⬝ᵥ L) with ht|ht
  · rw [abs_of_nonneg ht];exact hu₁
  rw [abs_of_nonpos ht,← sub_eq_add_neg];exact hu₂

end StatePeaks.Proof.PlanarProof.Observation
