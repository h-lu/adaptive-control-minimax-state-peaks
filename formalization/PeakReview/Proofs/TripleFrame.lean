module

public import PeakReview.Proofs.TwinCase

/-! A two-dimensional section supported on the first three coordinates, with a fourth transverse direction. -/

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

def front3 (s : Vec 4) : Vec 3 := fun i => s i.castSucc
def embed (p : Vec 3) : Vec 4 := ![p 0,p 1,p 2,0]
def avg (e : ℝ) : Vec 4 := ![e,e,e,0]
def ray (e : ℝ) : Vec 4 := ![-e,-e,-e,1]
def central (s : Vec 4) (b : ℝ) : Set (Vec 3) := fiber (box 3 b) (front3 s) 0
def region (s : Vec 4) (b e : ℝ) : Set (Vec 4) :=
  {x | ∃ p ∈ central s b, ∃ t : ℝ, |t| ≤ 1 ∧ x = embed p + t • ray e}
def family (s : Vec 4) (b e : ℝ) : Rows 4 :=
  fun i => if i = 3 then {0} else region s b e

@[simp] theorem embed_cast (p : Vec 3) (i : Fin 3) : embed p i.castSucc = p i := by
  fin_cases i <;> rfl
@[simp] theorem avg_cast (e : ℝ) (i : Fin 3) : avg e i.castSucc = e := by fin_cases i <;> rfl
@[simp] theorem ray_cast (e : ℝ) (i : Fin 3) : ray e i.castSucc = -e := by fin_cases i <;> rfl
theorem embed_dot (p : Vec 3) (s : Vec 4) : embed p ⬝ᵥ s = p ⬝ᵥ front3 s := by
  rw [dotProduct,Fin.sum_univ_castSucc,dotProduct]
  simp only [embed_cast,front3,show embed p (Fin.last 3) = 0 from rfl,zero_mul,add_zero]

theorem avg_dot (e : ℝ) (s : Vec 4) : avg e ⬝ᵥ s = e*(s 0+s 1+s 2) := by
  simp [dotProduct,avg,Fin.sum_univ_four];ring

theorem ray_dot (e : ℝ) (s : Vec 4) : ray e ⬝ᵥ s = s 3 - e*(s 0+s 1+s 2) := by
  simp [dotProduct,ray,Fin.sum_univ_four];ring

theorem in_cube (he : 0 ≤ e) (hc : b+(|a|+1)*e ≤ 1)
    (hp : p ∈ box 3 b) (ht : |r| ≤ 1) : a • avg e + (embed p+r • ray e) ∈ box 4 1 := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    change |a*0 + (0+r*1)| ≤ 1
    simpa using ht
  | cast i =>
    simp only [Pi.add_apply,Pi.smul_apply,avg_cast,embed_cast,ray_cast,smul_eq_mul]
    apply (abs_add_le _ _).trans
    apply (add_le_add le_rfl (abs_add_le _ _)).trans
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg he]
    nlinarith [hp i]

theorem shifted {a : ℝ} (he : 0 ≤ e) (he' : e*(s 0+s 1+s 2) = 1) (hs : s 3 = 1)
    (h : b+(|a|+1)*e ≤ 1) (hx : x ∈ region s b e) :
    a • avg e + x ∈ fiber (box 4 1) s a := by
  obtain ⟨p,hp,t,ht,rfl⟩ := hx
  refine ⟨in_cube he h hp.1 ht,?_⟩
  rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,embed_dot,hp.2,avg_dot,
    ray_dot,he',hs]
  simp

theorem transverse (hq : 0 < q) (hs : s 3 = 1) (he : 0 ≤ e)
    (he' : e*(s 0+s 1+s 2) = 1) {δ : Vec 4} (hδ : δ 3 = 0)
    (h : ∀ i, b+(|δ i|+1)*e ≤ 1) (ha : |a| = 1)
    (hm : force q (target q) 2 (q*q) (family s b e) (high q s (u+δ) 3 a)) :
    victory q s u := by
  let m := fun i => if i = 3 then a • (1 : Vec 4) else δ i • avg e
  let y := δ + (a*total s) • axis 3
  let w := (a*q) • axis (3 : Fin 4)
  refine use_response (y := y) (w := w) (z := high q s (u+δ) 3 a) ?_ ?_
    (translate_force m ?_ hm)
  · intro i
    simp [w,axis]
    split <;> simp [hq.le,abs_mul,ha,abs_of_pos hq]
  · rw [high,mul_add,add_smul]
    unfold y w
    abel
  intro i p hp
  by_cases hi : i=3
  · subst i
    have : p=0 := by simpa [family] using hp
    subst p
    simp [m,y,axis,exactRows,fiber,prior,smul_dotProduct,total,dot_one,
      box_scalar (ones_box 4) ha.le,hδ]
  rw [family,ite_eq_right hi] at hp
  rw [exactRows,show y i = δ i by simp [y,axis,hi],show m i = δ i • avg e by simp [m,hi]]
  exact shifted he he' hs (h i) hp

