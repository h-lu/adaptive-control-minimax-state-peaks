module

public import PeakReview.Proofs.TripleFrame

/-! Projection onto the three free coordinates in both three-large cases of Appendix F. -/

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

def hat (e : ℝ) (z v : Vec 4) := front3 (v - ((ray e ⬝ᵥ v)/(ray e ⬝ᵥ z)) • z)
def moved (e : ℝ) (z : Vec 4) (p : Vec 3) := subtract z (ray e) (embed p)

theorem moved_eval (e : ℝ) (z v : Vec 4) (p : Vec 3) :
    moved e z p ⬝ᵥ v = p ⬝ᵥ hat e z v := by rw [moved,adjust_eval,embed_dot];rfl

theorem moved_diff (e : ℝ) (z : Vec 4) (p : Vec 3) (i j : Fin 3) :
    moved e z p i.castSucc - moved e z p j.castSucc = p i - p j := by
  simp [moved,subtract]

theorem central_neg (h : p ∈ central s b) : -p ∈ central s b :=
  ⟨neg_box h.1,by rw [neg_dotProduct,h.2,neg_zero]⟩

theorem kept {i : Fin 4} (hi : i ≠ 3)
    (hr : 0 ≤ r) (hp : p ∈ central s b) (hn : ray e ⬝ᵥ z ≠ 0)
    (hj : |p ⬝ᵥ front3 z| ≤ J) (hk : J ≤ |ray e ⬝ᵥ z|)
    (hw : |x i| ≤ |ray e ⬝ᵥ z| - J + r) :
    moved e z p ∈ halfDiff (cut (family s b e) z x r i) := by
  rw [cut,family,ite_eq_right hi]
  apply retained_subtract hn hr _ (by rw [embed_dot];exact hj.trans hk)
    (by rw [embed_dot];linarith)
  intro t ht
  have he : embed (-p) = -embed p := by ext j;fin_cases j <;> simp [embed]
  exact ⟨⟨p,hp,t,ht,rfl⟩,⟨-p,central_neg hp,t,ht,by rw [he]⟩⟩

def projected (s : Vec 4) (b q : ℝ) (y : Vec 3) :=
  ∃ d ∈ central s b, d ⬝ᵥ y = 0 ∧ ∃ p ∈ central s b, ∃ i j : Fin 3,
    1 ≤ |d i-d j| ∧ 16+q+q*q ≤ |d i-d j| * |p ⬝ᵥ y|

theorem project_last (hq : 0 < q)
    (hn : ray e ⬝ᵥ z ≠ 0) (hj : ∀ p ∈ central s b, |p ⬝ᵥ front3 z| ≤ J)
    (hk : J ≤ |ray e ⬝ᵥ z|) (hw : w ∈ box 3 (|ray e ⬝ᵥ z|-J+q*q))
    (he : projected s b q (hat e z v)) :
    force q (target q) 1 (q*q*q) (cut (family s b e) z (embed w) (q*q)) v := by
  obtain ⟨d,hd,ho,p,hp,i,j,h1,hl⟩ := he
  let F := cut (family s b e) z (embed w) (q*q)
  have hh (p) (hp : p ∈ central s b) (l : Fin 4) (h : l ≠ 3) :
      moved e z p ∈ halfDiff (F l) := by
    refine kept h (by positivity) hp hn (hj p hp) hk ?_
    cases l using Fin.lastCases with
    | last => exact (h rfl).elim
    | cast l => rw [embed_cast];exact hw l
  have hf : populated F := by
    intro l
    by_cases h : l=3
    · subst l
      exact ⟨0,by simp [family],by simp [embed,mul_self_nonneg]⟩
    obtain ⟨a,ha,_⟩ := hh d hd l h
    exact ⟨a,ha⟩
  have hne : i ≠ j := by rintro rfl;norm_num at h1
  have he' := (moved_diff e z d i j).symm
  rw [he'] at h1 hl
  apply two_free hq hf (hh d hd) (by rw [moved_eval,ho]) (hh p hp)
    (Fin.castSucc_ne_last i) (Fin.castSucc_ne_last j) (Fin.castSucc_injective 3 |>.ne hne)
    (h1.trans (abs_sub _ _))
  rw [moved_eval]
  exact hl.trans (mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _))

theorem project_step (hq : 0 < q)
    (hn : 0 < |ray e ⬝ᵥ z|) (hj : ∀ p ∈ central s b, |p ⬝ᵥ front3 z| ≤ J)
    (hk : J ≤ |ray e ⬝ᵥ z|) (hH : H ≤ |ray e ⬝ᵥ z|-J+q*q)
    (he : ∀ u : Vec 4, ∃ w ∈ box 3 H, projected s b q (hat e z (u+embed w))) :
    force q (target q) 2 (q*q) (family s b e) z := by
  intro u
  obtain ⟨w,hw,h⟩ := he u
  exact respond (embed w) (project_last hq (abs_pos.mp hn) hj hk (fun i => (hw i).trans hH) h)

