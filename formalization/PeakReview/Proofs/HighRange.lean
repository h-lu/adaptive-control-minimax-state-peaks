module

public import PeakReview.Proofs.HighRefine

/-! The lower projection bound and the reciprocal loss evaluated on the same point. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

namespace High

variable {B : Box} {M N : ℚ}

structure Region (B : Box) (p : Trial) (M N : ℚ)  : Prop extends Live B p where
  mp : (0:ℝ) < M
  np : (0:ℝ) < N
  hm : p.m ≤ M
  hn : p.nMag ≤ N

theorem Live.region (h : Live B p) :
    ∃ M N, Region B p M N ∧ B.accept = B.finish M N := by
  obtain ⟨M,N,hm,hn,he⟩ := h.after_refine
  rw [he,Box.padded]
  refine ⟨_,_,⟨h,?_,?_,?_,?_⟩,rfl⟩ <;> push_cast
  · exact lt_max_of_lt_right (by norm_num)
  · exact lt_max_of_lt_right (by norm_num)
  · exact le_max_of_le_left hm
  exact le_max_of_le_left hn

theorem Region.j_bound (h : Region B p M N) : 0 ≤ (B.j M:ℝ) ∧ (B.j M:ℝ) ≤ p.nMag := by
  have h₁ : (B.s:ℝ)-1+(2*B.f-1)*p.m ≤ p.nMag := by
    linarith only [h.srange.1,h.d.before.1,h.d.Lsum,mul_le_mul_of_nonneg_right h.frange.1 (m0 p)]
  have h₂ : (B.t:ℝ)-1 ≤ p.m+p.nMag := by
    linarith only [h.trange.1,h.d.before.2.2.1,h.d.Jsum,mul_nonneg h.d.G01.1 (n0 p)]
  have h₃ : 0 ≤ (B.j₀ M:ℝ) ∧ (B.j₀ M:ℝ) ≤ p.nMag := by
    rw [Box.j₀];push_cast
    refine ⟨le_max_left _ _,max_le (n0 p) (max_le ?_ (by linarith [h.hm]))⟩
    rcases le_total 0 (2*(B.f:ℝ)-1) with he|he
    · linarith only [h₁,mul_nonneg he (m0 p),min_le_left 0 ((2*(B.f:ℝ)-1)*M)]
    linarith only [h₁,mul_le_mul_of_nonpos_left h.hm he,min_le_right 0 ((2*(B.f:ℝ)-1)*M)]
  rw [Box.j]
  split
  next he =>
    have hf : 1 ≤ 2*(B.f:ℝ) := by simpa using real_le he
    push_cast
    refine ⟨le_max_of_le_left h₃.1,max_le h₃.2 ?_⟩
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 2*B.f)]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hf)]
  exact h₃

theorem product_loss {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hg : g ≤ 1) (hh : h ≤ 1) (he : h*(g+u) ≤ 1) :
    min (u*x) (u*y/(1+u)) ≤ (1-g)*x+(1-h)*y := by
  have h₁ := sub_nonneg.mpr hg
  have h₂ := sub_nonneg.mpr hh
  have hp : 0 < 1+u := by linarith
  have hv : g+u-1 ≤ (1-h)*(1+u) := by linarith only [he,mul_nonneg h₁ h₂]
  rcases le_total (g+u) 1 with h₀|h₀
  · apply min_le_of_left_le
    linarith only [mul_le_mul_of_nonneg_right h₀ hx,mul_nonneg h₂ hy]
  rcases le_total (x*(1+u)) y with ht|ht
  · apply min_le_of_left_le
    linarith only [mul_le_mul_of_nonneg_right hv hx,mul_le_mul_of_nonneg_left ht h₂]
  apply min_le_of_right_le
  rw [div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hv hy,mul_le_mul_of_nonneg_left ht h₁]

