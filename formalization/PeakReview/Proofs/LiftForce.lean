module

public import PeakReview.Proofs.Pressure

/-! Restore the radius after a normalized attack and replay the resulting finite history. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower

variable {D R q r : ℝ} {F G : Rows n} {x u : Vec n} {t : ℕ}

theorem lift_separation {a : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hs : ∀ i, ∀ p ∈ F i, D • p ∈ G i) (h : separated R F x) :
    separated (D*a*R) G (a • x) := by
  obtain ⟨hf,i,d,⟨p,hp,s,hs',hd⟩,he⟩ := h
  refine ⟨?_,i,D • d,
    ⟨_,hs i p hp,_,hs i s hs',by rw [hd];module⟩,?_⟩
  · intro j
    obtain ⟨p,hp⟩ := hf j
    exact ⟨_,hs j p hp⟩
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,
    abs_mul,abs_of_pos (mul_pos hD ha)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem lift_force (hD : 0 < D) (K : Policy n) (h : List (Vec n)) (hx : h.head? = some 0)
    {a : ℝ} (ha : 0 < a) (hz : lastState h = a • x)
    (hs : ∀ i, ∀ p ∈ F i, D • p ∈ rowsAt (prior n D) K h i)
    (hr : (D*a)*r = 1) (hf : force D⁻¹ R t r F x) :
    ∃ l : List (Vec n), l.head? = some 0 ∧ l.length = h.length + t ∧
      separated (D*a*D^t*R) (rowsAt (prior n D) K l) (lastState l) := by
  induction t generalizing h a r F x with
  | zero =>
    refine ⟨h,hx,rfl,?_⟩
    rw [hz,pow_zero,mul_one]
    exact lift_separation hD ha hs hf
  | succ t ih =>
    let b := D*a
    have hb : 0 < b := mul_pos hD ha
    let u := b⁻¹ • K h
    obtain ⟨z,hf'⟩ := hf u
    have hn : h ≠ [] := by rintro rfl;contradiction
    let g := h ++ [b • z]
    have hsub : ∀ i, ∀ p ∈ cut F x (z-u) r i, D • p ∈ rowsAt (prior n D) K g i := by
      intro i p hp
      unfold g
      rw [rows_snoc _ _ hn,hz]
      refine ⟨hs i p hp.1,?_⟩
      have hu : b • u = K h := smul_inv_smul₀ hb.ne' _
      have he : (D • p) ⬝ᵥ (a • x) - (b • z - K h) i = b * (p ⬝ᵥ x - (z-u) i) := by
        rw [←hu,←smul_sub,smul_dotProduct,dotProduct_smul]
        simp only [smul_eq_mul,Pi.smul_apply,b]
        ring
      rw [he,abs_mul,abs_of_pos hb]
      exact (mul_le_mul_of_nonneg_left hp.2 hb.le).trans_eq hr
    have hhead : g.head? = some 0 := by rw [show g = _ from rfl,List.head?_append_of_ne_nil _ hn,hx]
    have hr' : D*b*(r*D⁻¹) = 1 := by
      rw [show D*b*(r*D⁻¹) = D*D⁻¹*(D*a*r) by dsimp [b];ring,hr,mul_inv_cancel₀ hD.ne',one_mul]
    obtain ⟨l,hl,hlen,hsep⟩ := ih g hhead hb (last_snoc _ _) hsub hr' hf'
    refine ⟨l,hl,?_,?_⟩
    · simp [hlen,g];omega
    rw [show D*a*D^(t+1)*R = D*b*D^t*R by rw [pow_succ];dsimp [b];ring]
    exact hsep

theorem from_first (hD : 0 < D) (K : Policy n) (hx : ‖x - K [0]‖ ≤ 1)
    (h : force D⁻¹ R t D⁻¹ (prior n 1) x) :
    ∃ l : List (Vec n), l.head? = some 0 ∧ l.length = t+2 ∧
      separated (D^(t+1)*R) (rowsAt (prior n D) K l) (lastState l) := by
  have hs : ∀ i, ∀ p ∈ prior n 1 i, D • p ∈ rowsAt (prior n D) K [0,x] i := by
    intro i p hp
    rw [show [0,x] = ([0] : List (Vec n)) ++ [x] from rfl,rows_snoc _ _ (by simp),
      rows_singleton,last_singleton]
    constructor
    · intro j
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hD]
      exact mul_le_of_le_one_right hD.le (hp j)
    rw [dotProduct_zero,zero_sub,abs_neg]
    exact (abs_coord _ i).trans hx
  obtain ⟨l,hl,hlen,hsep⟩ := lift_force (x := x) hD K [0,x] rfl zero_lt_one (one_smul ℝ x).symm
    hs (by rw [mul_one,mul_inv_cancel₀ hD.ne']) h
  exact ⟨l,hl,by simp [hlen,Nat.add_comm],by rwa [mul_one,←pow_succ'] at hsep⟩

theorem force_cost (hD : 0 < D) (K : Policy n) (hx : ‖x - K [0]‖ ≤ 1)
    (h : force D⁻¹ R t D⁻¹ (prior n 1) x) :
    ENNReal.ofReal (1+D^(t+1)*R) ≤ through D K (t+2) := by
  obtain ⟨l,hl,hlen,hsep⟩ := from_first hD K hx h
  rw [←hlen]
  exact separated_cost hl hsep

theorem force_pair (hD : 0 < D) (K : Policy n) (hx : ‖x - K [0]‖ ≤ 1)
    (h : force D⁻¹ R t D⁻¹ (prior n 1) x) :
    ∃ (A : Plant n) (w : Noise n), fits (prior n D) A ∧ legal w ∧
      separated (D^(t+1)*R) (rowsAt (prior n D) K (path K A w 0 (t+1))) (state K A w 0 (t+1)) := by
  obtain ⟨l,hl,hlen,hsep⟩ := from_first hD K hx h
  obtain ⟨A,hA⟩ := exists_fits hsep.1
  obtain ⟨ha,w,hw,hp,_⟩ := fits_replay hl hA
  rw [hlen,show t+2-1 = t+1 from rfl] at hp
  exact ⟨A,w,ha,hw,by rw [state,hp];exact hsep⟩

