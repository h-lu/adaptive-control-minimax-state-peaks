module

public import PeakReview.Proofs.SupportSign

/-! Symmetric box enlargement and centered slab upper bounds. -/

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

variable {h L M δ α β γ : ℝ} {fine : Bool} {I J : ZI}

theorem cross_sign (v z : Point) :
    |cross (-v) z| = |cross v z| ∧ |cross v (-z)| = |cross v z| := by
  rw [show cross (-v) z = -cross v z by simp [cross];ring,
    show cross v (-z) = -cross v z by simp [cross];ring,abs_neg]
  exact ⟨rfl,rfl⟩

theorem front_cross (hv : rayIn N P v) (hz : rayIn N Q z) :
    |cross (front P v) (front Q z)| = |cross v z| := by
  rcases front_cases hv with h|h <;> rcases front_cases hz with k|k <;>
    conv => rhs;rw [h,k]
  all_goals simp only [(cross_sign ..).1,(cross_sign ..).2]

theorem det_cuts (hn : 0 < N) (hd : d=N ∨ d=1) (hv : rayIn N P v) (hz : rayIn N Q z)
    (ha : magIn N X a) (hb : magIn N Y b)
    (hr : (N:ℝ)*|planePair a b ⬝ᵥ v| ≤ r) (hg : (N:ℝ)*|planePair a b ⬝ᵥ z| ≤ g) :
    let raw := tightenI d P Q X Y r g (crossI (N/d) P Q)
    holdsI (N*d) raw (cross (front P v) (front Q z)) ∧
      magIn (N*d) (absI raw) |cross v z| := by
  have h := (determinantCuts N d P Q _ _ X Y a b r g hn hd (direct hv) (direct hz) ha hb
    (by rw [proj_front hv];exact hr) (by rw [proj_front hz];exact hg)).2
  intro _
  exact ⟨h,by rw [←front_cross hv hz];exact absolute (mul_pos hn (scales hn hd).1) h⟩

theorem enlarge (ha : a ≤ α) (hb : b ≤ β) (he : e ≤ γ)
    (hf : f ∈ sliced z c a b e) : f ∈ sliced z c α β γ :=
  ⟨hf.1.trans ha,hf.2.1.trans hb,hf.2.2.trans he⟩

theorem support_le (ha : a ≤ α) (hb : b ≤ β) (he : e ≤ γ)
    (hn : (sliced z c a b e).Nonempty) (v : Point) :
    supportAt v z c a b e ≤ supportAt v z c α β γ := by
  obtain ⟨f,hf,heq⟩ := (Slab.cap_attained hn v).1
  exact heq.ge.trans (Slab.support (enlarge ha hb he hf) v)

theorem over (hn : 0 < N) (h : (N:ℝ)*a ≤ A) : a ≤ A/N :=
  (le_div_iff₀ (num hn)).mpr ((mul_comm _ _).le.trans h)

theorem up_nonneg (hn : 0 < N) (ha : 0 ≤ a) (hu : (N:ℝ)*a ≤ A) : 0 ≤ A := by
  exact_mod_cast (mul_nonneg (num hn).le ha).trans hu

theorem central_up (hn : 0 < N) (hd : 0 < d)
    (hv : rayIn N P v) (hz : rayIn N Q z) (ht : magIn (N*d) Z |cross v z|)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hA : (N:ℝ)*a ≤ A) (hB : (N:ℝ)*b ≤ B) (hE : (N:ℝ)*e ≤ E) :
    (N:ℝ)*supportAt v z 0 a b e ≤ slabBound N d P Q Z.hi E A B := by
  have hs : (sliced z 0 a b e).Nonempty := ⟨0,by simp [sliced,ha,hb,he]⟩
  exact (mul_le_mul_of_nonneg_left
    (support_le (over hn hA) (over hn hB) (over hn hE) hs v) (num hn).le).trans
      (central hn hd hv hz (up_nonneg hn he hE) (up_nonneg hn ha hA) (up_nonneg hn hb hB) ht)

theorem rad_central (hs : (sliced z c 1 1 1).Nonempty) (v : Point) :
    measuredRad v z c ≤ supportAt v z 0 1 1 1 := by
  obtain ⟨p,hp,he⟩ := (Slab.cap_attained hs v).1
  obtain ⟨f,hf,hq⟩ := (Slab.cap_attained ⟨_,Slab.opposite hp⟩ v).1
  have ha (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |(2:ℝ)⁻¹*(x+y)| ≤ 1 :=
    by rw [abs_mul,abs_inv,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith [abs_add_le x y]
  have hh : (2:ℝ)⁻¹ • (p+f) ∈ sliced z 0 1 1 1 := by
    refine ⟨ha _ _ hp.1 hf.1,ha _ _ hp.2.1 hf.2.1,?_⟩
    rw [smul_dotProduct,smul_eq_mul,add_dotProduct,sub_zero,
      show p ⬝ᵥ z+f ⬝ᵥ z = p ⬝ᵥ z-c+(f ⬝ᵥ z- -c) by ring]
    exact ha _ _ hp.2.2 hf.2.2
  have ht := Slab.support hh v
  rw [smul_dotProduct,smul_eq_mul,add_dotProduct] at ht
  change p ⬝ᵥ v = _ at he
  change f ⬝ᵥ v = _ at hq
  rw [measuredRad,←he,←hq]
  linarith only [ht]

