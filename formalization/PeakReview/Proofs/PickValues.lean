module

public import PeakReview.Proofs.PickStrip

/-! Realize every normalized value by a physical row and recover the upper and lower half widths without a sign convention. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

variable {A B C r : ℝ} {v : Chart}

def image (v : Chart) (r A B C : ℝ) := {t | ∃ x y, incident v r A B C x y ∧ v.X*x+v.Y*y = t}

def vals (b : SwitchPair) (i : Fin 2) := image (chart b) (resp b i) 1 1 (chart b).p

theorem realize (h : b.valid) (i : Fin 2) :
    vals b i = (fun t => rev b*t+0) '' evals (single b.Z b.V i) b.V := by
  rw [single_iff h]
  ext t
  constructor
  · rintro ⟨x,y,hxy,rfl⟩
    obtain ⟨f,hx,hy⟩ := coords b x y
    have hf : f ∈ centered b i 1 1 (chart b).p := by
      change incident _ _ _ _ _ _ _
      rw [hx,hy];exact hxy
    exact ⟨_,eval_mem hf b.V,by simp only [add_zero,coord_V h,hx,hy]⟩
  rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
  exact ⟨_,_,hf,by simp only [add_zero,coord_V h]⟩

theorem nonempty (h : b.valid) (i : Fin 2) : (vals b i).Nonempty := by
  rw [realize h]
  exact (eval_ne (full h.1 i).1 b.V).image _

theorem center_image (h : b.valid) :
    rev b*(b.f ⬝ᵥ b.V) ∈ image (chart b) (resp b b.i)
      (1-|(chart b).a|) (1-(chart b).b) ((chart b).p-(chart b).diff) :=
  ⟨_,_,center_mem h,(coord_V h _).symm⟩

theorem measure (h : b.valid) (i : Fin 2) :
    mid (vals b i) = rev b*mid (evals (single b.Z b.V i) b.V) ∧ rad (vals b i) = b.R i := by
  have hf := full h.1 i
  simpa only [rev_abs,one_mul,add_zero,SwitchPair.R] using
    affine_rad (eval_ne hf.1 b.V) (eval_compact hf.2.1 b.V) (realize h i)

theorem distance (h : b.valid) :
    rad (vals b b.i) - |rev b*(b.f ⬝ᵥ b.V)-mid (vals b b.i)| = b.distance := by
  obtain ⟨hm,hr⟩ := measure h b.i
  rw [hm,hr,←mul_sub,abs_mul,rev_abs,one_mul];rfl

theorem section_values (hk : 0 < v.k) (r A B C : ℝ) :
    image v r A B C = Slice.values A (v.k*B) C r v.X (v.Y/v.k) 0 := by
  ext t
  constructor
  · rintro ⟨x,y,⟨hx,hy,hz⟩,rfl⟩
    refine ⟨x,v.k*y,r-(x+v.k*y),hx,?_,hz,by ring,?_⟩
    · rw [abs_mul,abs_of_pos hk];exact mul_le_mul_of_nonneg_left hy hk.le
    rw [zero_mul,add_zero,←mul_assoc,div_mul_cancel₀ _ hk.ne']
  rintro ⟨x,y,z,hx,hy,hz,he,rfl⟩
  refine ⟨x,y/v.k,⟨hx,?_,?_⟩,?_⟩
  · rw [abs_div,abs_of_pos hk,div_le_iff₀ hk,mul_comm B];exact hy
  · rw [mul_div_cancel₀ _ hk.ne',←he,add_sub_cancel_left];exact hz
  ring

theorem interval_eq (hk : 0 < (chart b).k) (i : Fin 2) :
    vals b i = (chart b).interval (resp b i) := by
  rw [vals,section_values hk,mul_one];rfl

theorem small_image (h : b.valid) (hk : 0 < (chart b).k) :
    rev b*(b.f ⬝ᵥ b.V) ∈ (chart b).smaller (resp b b.i) := by
  have hh := center_image h
  rw [section_values hk,mul_sub,mul_one] at hh
  exact hh

