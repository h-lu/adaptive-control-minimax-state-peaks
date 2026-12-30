module

public import PeakReview.Proofs.FourMinor

/-! Producing a large third minor while preserving two independent zero-response rows. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

open Attack

theorem boost (g u : Vec 4) (i : Fin 4) (a : ℝ) (hr : 0 ≤ r) :
    ∃ b : ℝ, |b| = 1 ∧ ∃ w ∈ box 4 r,
      |g i| * |a| + r * mass g ≤ |g ⬝ᵥ (u+(b*a) • axis i+w)| := by
  let s := outwardUnit (g ⬝ᵥ u)
  let b := s*outwardUnit (g i*a)
  let w := (s*r) • outer g
  refine ⟨b,by simp [b,s,abs_mul],w,?_,?_⟩
  · intro j;simp [w,s,abs_mul,outer,abs_of_nonneg hr]
  have he : b*a*g i = s*(|g i| * |a|) := by
    rw [←abs_mul,←outward_mul (g i*a)]
    unfold b
    ring
  have hp : 0 ≤ mass g := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [dotProduct_add,dotProduct_add,dotProduct_smul,smul_eq_mul,dot_axis,he,
    show g ⬝ᵥ w = s*(r*mass g) by unfold w mass;rw [dotProduct_smul,dot_outer,smul_eq_mul,mul_assoc],
    add_assoc,←mul_add,outward_add _ (show 0 ≤ |g i| * |a|+r*mass g by positivity)]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem empty_response {y : Vec 4} {p : Vec 4} (h : j ≠ k) (hy : y j = 0)
    (hp : p ∈ flat s) (hz : p ⬝ᵥ z = 0) :
    p ∈ halfDiff (exactRows (deck s k) z y j) := by
  rw [exactRows,deck,ite_eq_right h,hy]
  exact symmetric_fiber hp (flat_neg hp) hz

theorem grow_last (hq : 0 < q) (hb : 0 < B s z)
    (hjk : j ≠ k) {y : Vec 4} (hy : ∀ l, l ≠ i → y l = 0) (hji : j ≠ i)
    (hf : populated (exactRows (deck s k) z y))
    (hm : (16+q+q*q) * B s z ≤ |cross4 s z i k j ⬝ᵥ v|) :
    force q (target q) 1 (q*q*q) (exactRows (deck s k) z y) v := by
  rw [cross4_det] at hm
  let e : Fin 3 → Fin 4 := ![i,k,j]
  obtain ⟨l,hl⟩ := outside (r := e) (by decide)
  have hil : i ≠ l := hl 0
  have hkl : k ≠ l := hl 1
  have hjl : j ≠ l := hl 2
  have hb' : 0 < largest (seq4 s z v) 2 := by rwa [B_eq]
  have hm' : 0 < |minor (seq4 s z v) e| := lt_of_lt_of_le (by positivity) hm
  obtain ⟨d,p,hd,hp,ho,ho',he⟩ := cofactor_pair (by decide : 1 ≤ 4) (seq4 s z v)
    e l hl hm' hb'
  rw [B_eq] at he
  have hd' : d ∈ flat s := ⟨(norm_iff zero_le_one).mp hd.le,ho 1 le_rfl (by decide)⟩
  have hp' : p ∈ flat s := ⟨hp,ho' 1 le_rfl (by decide)⟩
  exact last_one (by positivity) hf (empty_response hjk (hy _ hji) hd' (ho 2 (by decide) (by decide)))
    (ho 3 (by decide) le_rfl) hjl
    (empty_response hkl.symm (hy _ hil.symm) hp' (ho' 2 (by decide) le_rfl))
    (add_le_add (((le_div_iff₀ hb).mpr hm).trans he)
      (le_mul_of_one_le_right (by positivity) (mass_one _ hd (by decide))))

theorem grow (hq : 0 < q) (hb : 0 < B s z) (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j)
    {p : Vec 4} (hp : p ∈ flat s)
    (hw : (16+q)*B s z ≤ |area s z k j| * |p ⬝ᵥ z|)
    (hm : B s z ≤ |area s z k j| + |area s z i j|) :
    middle q s z k := by
  intro u
  let g := cross4 s z i k j
  obtain ⟨b,hs,w,hw',hl⟩ := boost g u i (p ⬝ᵥ z) (mul_pos hq hq).le
  let y := (b*(p ⬝ᵥ z)) • axis i
  let v := u+y+w
  have hy (l) (h : l ≠ i) : y l = 0 := by simp [y,axis,h]
  refine use_response (w := w) (y := y) (z := v) hw' rfl
    (grow_last (i := i) hq hb hkj.symm hy hij.symm ?_ ?_)
  · intro l
    by_cases h : l = i
    · subst l
      refine ⟨b • p,?_,?_⟩
      · rw [deck,ite_eq_right hik]
        exact flat_scale hp hs.le
      simp [y,axis,smul_dotProduct]
    exact ⟨0,deck_zero _ _ _,by rw [zero_dotProduct,hy l h]⟩
  obtain ⟨hgi,hgk⟩ := cross4_new s z hik hij hkj
  have hmass : B s z ≤ mass g := by
    refine le_trans ?_ (two_coords g hik.symm)
    rwa [show g i = _ from hgi,show g k = _ from hgk,abs_neg]
  apply le_trans _ hl
  rw [show g i = _ from hgi,add_mul (16+q)]
  exact add_le_add hw (mul_le_mul_of_nonneg_left hmass (by positivity))

