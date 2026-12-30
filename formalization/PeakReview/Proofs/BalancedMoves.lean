module

public import PeakReview.Proofs.BalancedGain

/-! Response choices after an arbitrary normalized third input. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Balanced

variable {K C P G H X Y t B : ℝ} {d p Z V : Vec 4}

def move (j i : Fin 4) (a x y : ℝ) : Vec 4 := a • axis 1 + x • axis j + y • axis i

theorem Pair.move_eval (h : Pair Z j i b c) (V : Vec 4) (a x y : ℝ) :
    let w := move j i a x y
    w 0 = 0 ∧ w 1 = a ∧ w i = y ∧ w j = x ∧
    L b (V+w) j = L b V j - (1+b)*a + x ∧ L c (V+w) i = L c V i - (1+c)*a + y := by
  intro w
  have hw : w 0 = 0 ∧ w 1 = a ∧ w i = y ∧ w j = x := by
    rcases h.idx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [w,move,axis]
  obtain ⟨h0,h1,hi,hj⟩ := hw
  exact ⟨h0,h1,hi,hj,by simp only [L,Pi.add_apply,hj,h1,h0];ring,
    by simp only [L,Pi.add_apply,hi,h1,h0];ring⟩

theorem Pair.move_box (h : Pair Z j i b c) {x y : ℝ} (ha : |a| ≤ R)
    (hx : |x| ≤ R) (hy : |y| ≤ R) : move j i a x y ∈ box 4 R := by
  intro k
  have hk : k=0 ∨ k=1 ∨ k=j ∨ k=i := by
    rcases h.idx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨h0,h1,hi,hj,_⟩ := h.move_eval 0 a x y
  rcases hk with rfl|rfl|rfl|rfl
  · rw [h0,abs_zero];exact (abs_nonneg _).trans ha
  · rwa [h1]
  · rwa [hj]
  rwa [hi]

theorem Pair.wide (h : Pair Z j i b c) (hh : 0 < H) (hk : H ≤ K)
    (hv : |L c V i| ≤ |L b V j|) (ht : R ≤ K+H) :
    ∃ w ∈ box 4 K, w 0=0 ∧ score Z (V+w) w H R := by
  let σ := outwardUnit (L b V j)
  have hs : |σ| = 1 := outward_abs _
  have hk' := hh.trans_le hk
  have hn : |σ*K| = K := by rw [abs_mul,hs,one_mul,abs_of_pos hk']
  have hn' : |-(σ*H)| = H := by rw [abs_neg,abs_mul,hs,one_mul,abs_of_pos hh]
  let w := move j i 0 (σ*K) (-(σ*H))
  obtain ⟨h0,h1,hi,_,hj,hi'⟩ := h.move_eval V 0 (σ*K) (-(σ*H))
  simp only [mul_zero,sub_zero] at hj hi'
  have h₁ : |L b (V+w) j| = |L b V j|+K := by rw [hj,outward_add _ hk'.le]
  have h₂ : |L c (V+w) i| ≤ |L c V i|+H := by
    rw [hi']
    exact (abs_add_le _ _).trans_eq (by rw [hn'])
  have h₃ : R ≤ |L b (V+w) j-L c (V+w) i| := by
    rw [hj,hi',show L b V j + σ*K-(L c V i + -(σ*H)) = (L b V j + σ*(K+H))-L c V i by ring]
    have hle := abs_sub (L b V j + σ*(K+H)-L c V i) (-(L c V i))
    rw [sub_neg_eq_add,sub_add_cancel,abs_neg,outward_add _ (by positivity)] at hle
    linarith
  refine ⟨w,h.move_box (by rw [abs_zero];exact hk'.le) hn.le (hn'.le.trans hk),h0,?_⟩
  exact h.score_one (by unfold w;rw [h1,abs_zero];exact hh.le) (by unfold w;rw [hi,hn'])
    (by linarith) (abs_pos.mp (by linarith [abs_nonneg (L b V j)])) h₃

theorem signed_ratio {a X Y : ℝ} (h : a*Y = t*X) (ha : |a| = 1)
    {Z : ℝ} (hz : a*Z = X) : Y=t*Z := by
  have ha' := abs_pos.mp (zero_lt_one.trans_eq ha.symm)
  apply mul_left_cancel₀ ha'
  rw [h,←hz]
  ring

