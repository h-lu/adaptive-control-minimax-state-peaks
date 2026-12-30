module

public import PeakReview.Proofs.SkewNormal

/-! The full three-large-coordinate construction for a spread above two. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Triple

variable {e H J : ℝ} {d p y w : Vec 3}

theorem skew_project (hq : 0 < q) (h : Skew s) (z u : Vec 4) (e : ℝ) :
    ∃ w ∈ box 3 (usable (total s)+q+q*q),
      projected s width q (hat e z (u+embed w)) := by
  obtain ⟨hs,hg,hr,he⟩ := skew_numbers h.lower.le h.upper.le hq
  let H := usable (total s)+q+q*q
  let p : Vec 3 := ![0,-width*(s 2/s 1),width]
  let f : Vec 3 := ![0,-1,1]
  have hw := width_pos
  have hp : p ∈ central s width := by
    constructor
    · intro i
      fin_cases i
      · exact abs_zero.le.trans hw.le
      · change |-width*(s 2/s 1)| ≤ width
        rw [abs_mul,abs_neg,abs_of_pos hw,abs_of_pos (div_pos (h.pos 2) (h.pos 1))]
        exact mul_le_of_le_one_right hw.le ((div_le_one (h.pos 1)).mpr h.h12)
      exact (abs_of_pos hw).le
    rw [dotProduct,Fin.sum_univ_three]
    change 0*s 0 + -width*(s 2/s 1)*s 1 + width*s 2 = 0
    rw [mul_assoc (-width),div_mul_cancel₀ _ (h.pos _).ne']
    ring
  have hf : f ∈ box 3 1 := by intro i;fin_cases i <;> norm_num [f]
  have h₀ : ray e ⬝ᵥ embed f = 0 := by rw [ray_dot];norm_num [embed,f]
  have hpf : p ⬝ᵥ f = width * (1+s 2/s 1) := by simp [p,f,dotProduct,Fin.sum_univ_three];ring
  obtain ⟨w,hw',h'⟩ := boost (a := gain (total s)) (H := H) (z := z) (e := e)
    u p f hf (by unfold H;positivity) (by rw [h₀,mul_zero,sub_zero,hpf];exact skew_gain h)
    (zero_le_one.trans hg)
  obtain ⟨d,hd,ho,i,j,hl⟩ := skew_normal h (hat e z (u+embed w))
  exact ⟨w,hw',d,hd,ho,p,hp,i,j,hs.trans hl,
    he.trans (mul_le_mul hl h' (by have := zero_le_one.trans hg;positivity) (abs_nonneg _))⟩

theorem small_scaled (hq : 0 < q) (h : Skew s) (hu : Small s u)
    (hw : ¬victory q s u) (hp : p ∈ central s width) :
    |p ⬝ᵥ front3 u| ≤ width*(16-total s) := by
  have hb := width_pos
  have hp' : width⁻¹ • p ∈ central s 1 := by
    refine ⟨?_,by rw [smul_dotProduct,hp.2,smul_zero]⟩
    intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hb,inv_mul_le_iff₀ hb,mul_one]
    exact hp.1 i
  have he := skew_small hq h hu hw hp'
  rwa [smul_dotProduct,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hb,inv_mul_le_iff₀ hb] at he

theorem skew_force (hq : 0 < q) (h : Skew s) :
    force q (target q) 3 q (prior 4 1) s := by
  intro u
  apply use_small hq h.pos
  intro hu
  by_contra hw
  let e := 1/(s 0+s 1+s 2)
  have hsum : 0 < s 0+s 1+s 2 := by linarith [h.sum,h.lower]
  have he : 0 < e := by unfold e;positivity
  let σ := outwardUnit (ray e ⬝ᵥ u)
  let z := high q s u 3 σ
  have hh : total s + q ≤ |ray e ⬝ᵥ z| := high_lower _ _ _ _ (by linarith [h.lower])
  have h0 : 0 < |ray e ⬝ᵥ z| := by linarith [h.lower]
  have hr := (skew_numbers h.lower.le h.upper.le hq).2.2.1
  unfold usable at hr
  apply hw
  apply transverse (b := width) (δ := 0) hq h.last he.le (one_div_mul_cancel hsum.ne') rfl
    (fun i => by simpa [e] using skew_radius h) (show |σ|=1 from outward_abs _)
  rw [add_zero]
  refine project_step (J := width*(16-total s)) hq h0 ?_ (by linarith)
    ?_ (skew_project hq h z · e)
  · intro p hp
    rw [show front3 z = front3 u from front_high ..]
    exact small_scaled hq h hu hw hp
  unfold usable
  linarith

