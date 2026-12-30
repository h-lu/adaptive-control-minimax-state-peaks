module

public import PeakReview.Proofs.LastForce

/-! One or two independent free rows, and simple rules for exact response constraints. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower

variable {D R q r : ℝ} {F G : Rows n} {x u : Vec n} {t : ℕ}

theorem last_one {i j : Fin n} {d p : Vec n} (hr : 0 ≤ r) (hp : populated F)
    (hd : d ∈ halfDiff (F i)) (ho : d ⬝ᵥ x = 0)
    (hne : i ≠ j) (hw : p ∈ halfDiff (F j))
    (he : R ≤ |d j| * |p ⬝ᵥ x| + r * mass d) : force q R 1 r F x := by
  let L : Vec n := fun k => if k = j then |p ⬝ᵥ x| else 0
  apply last_width (L := L) hr hp hd ho (by simp [L,hne])
  · intro k hk
    by_cases h : k = j
    · subst k;exact ⟨_,hw,by simp [L]⟩
    simp [L,h] at hk
  simpa [L] using he

theorem last_double {i j k : Fin n} {d p : Vec n} (hr : 0 ≤ r) (hp : populated F)
    (hd : d ∈ halfDiff (F i)) (ho : d ⬝ᵥ x = 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hw : p ∈ halfDiff (F j)) (hw' : p ∈ halfDiff (F k))
    (he : R ≤ (|d j| + |d k|) * |p ⬝ᵥ x| + r * mass d) : force q R 1 r F x := by
  let L : Vec n := fun a => (if a = j then |p ⬝ᵥ x| else 0) + (if a = k then |p ⬝ᵥ x| else 0)
  apply last_width (L := L) hr hp hd ho (by simp [L,hij,hik])
  · intro a ha
    by_cases h : a = j
    · subst a;exact ⟨_,hw,by simp [L,hjk]⟩
    by_cases h' : a = k
    · subst a;exact ⟨_,hw',by simp [L,h]⟩
    simp [L,h,h'] at ha
  simpa [L,mul_add,Finset.sum_add_distrib,add_mul] using he

def exactRows (F : Rows n) (x y : Vec n) : Rows n := fun i => fiber (F i) x (y i)

theorem use_response {y w z : Vec n} (hw : w ∈ box n r) (he : z = u+y+w)
    (h : force q R t (r*q) (exactRows F x y) z) : reply q R t r F x u := by
  refine ⟨z,force_mono (G := exactRows F x y) ?_ le_rfl h⟩
  rintro i p ⟨hp,hp'⟩
  refine ⟨hp,?_⟩
  rw [he,show u+y+w-u = y+w by abel,hp',Pi.add_apply,sub_add_cancel_left,abs_neg]
  exact hw i

theorem symmetric_fiber {S : Set (Vec n)} {p : Vec n} (hp : p ∈ S) (hm : -p ∈ S)
    (ho : p ⬝ᵥ x = 0) : p ∈ halfDiff (fiber S x 0) :=
  half_symm ⟨hp,ho⟩ ⟨hm,by rw [neg_dotProduct,ho,neg_zero]⟩

theorem fiber_pair {S : Set (Vec n)} {p d : Vec n} {a : ℝ}
    (hp : p+d ∈ S) (hm : p-d ∈ S) (he : p ⬝ᵥ x = a) (ho : d ⬝ᵥ x = 0) :
    d ∈ halfDiff (fiber S x a) :=
  half_pair ⟨hp,by rw [add_dotProduct,he,ho,add_zero]⟩
    ⟨hm,by rw [sub_dotProduct,he,ho,sub_zero]⟩

theorem neg_box {p : Vec n} (h : p ∈ box n D) : -p ∈ box n D := by
  intro i
  rw [Pi.neg_apply,abs_neg]
  exact h i

theorem zero_box (n : ℕ) : (0 : Vec n) ∈ box n 1 := by intro i;simp
theorem ones_box (n : ℕ) : (1 : Vec n) ∈ box n 1 := by intro i;simp

theorem signed_cover (u : Vec n) (h : ∀ i, 0 ≤ u i) (h' : ∀ i, u i ≤ 2) :
    ‖(1 : Vec n)-u‖ ≤ 1 := by
  rw [norm_iff zero_le_one]
  intro i
  simp only [Pi.sub_apply,Pi.one_apply,abs_le]
  constructor <;> linarith [h i,h' i]

