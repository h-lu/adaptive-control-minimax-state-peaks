module

public import PeakReview.Proofs.BalancedPlane

/-! Exhibiting the projected row for each scalar estimate, and recording which rows remain free. -/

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

theorem Pair.diff_row (h : Pair Z j i b c) (V : Vec 4) :
    ∃ p ∈ W Z, p ⬝ᵥ V = L b V j - L c V i := by
  refine ⟨comb j i b c 1 (-1),h.inside abs_one.le (by simp) ?_ ?_,?_⟩
  · rw [mul_one,mul_neg_one,←sub_eq_add_neg];exact h.gap
  · rw [show (1+b)*1 + (1+c)*(-1) = b-c by ring];exact h.gap
  rw [comb_dot];ring

theorem Pair.end_row (h : Pair Z j i b c) (hb : b ≤ 1) (V : Vec 4) :
    ∃ p ∈ W Z, p ⬝ᵥ V = L b V j - b/(1+c) * L c V i := by
  have hc := h.c0
  have hle : |b/(1+c)| ≤ 1 := by
    rw [abs_div,abs_of_nonneg h.b0,abs_of_pos (by positivity : 0 < 1+c)]
    exact (div_le_self h.b0 (le_add_of_nonneg_right hc)).trans hb
  refine ⟨comb j i b c 1 (-(b/(1+c))),h.inside abs_one.le (by rwa [abs_neg]) ?_ ?_,?_⟩
  · rw [show b*1+c* -(b/(1+c)) = b/(1+c) by field_simp;ring]
    exact hle
  · rw [show (1+b)*1+(1+c)* -(b/(1+c)) = 1 by field_simp;ring]
    exact abs_one.le
  rw [comb_dot];ring

theorem Pair.best (h : Pair Z j i b c) (hb : b ≤ 1) (hc : c ≤ 1)
    (hr : L c V i = t * L b V j) :
    ∃ p ∈ W Z, estimate b c t * |L b V j| ≤ |p ⬝ᵥ V| := by
  suffices he : ∃ p ∈ W Z, p ⬝ᵥ V = estimate b c t * L b V j by
    obtain ⟨p,hp,hv⟩ := he
    refine ⟨p,hp,?_⟩
    rw [hv,abs_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
  unfold estimate
  rcases le_total (max (1-b/(1+c)*t) (t-c/(1+b))) (1-t) with h₁|h₁
  · rw [max_eq_left h₁]
    obtain ⟨p,hp,hv⟩ := h.diff_row V
    exact ⟨p,hp,by rw [hv,hr];ring⟩
  rw [max_eq_right h₁]
  rcases le_total (t-c/(1+b)) (1-b/(1+c)*t) with h₂|h₂
  · rw [max_eq_left h₂]
    obtain ⟨p,hp,hv⟩ := h.end_row hb V
    exact ⟨p,hp,by rw [hv,hr];ring⟩
  rw [max_eq_right h₂]
  obtain ⟨p,hp,hv⟩ := h.flip.end_row hc V
  exact ⟨p,hp,by rw [hv,hr];ring⟩

def score (Z V w : Vec 4) (H T : ℝ) :=
  ∃ d ∈ W Z, 2 ≤ mass d ∧ d ⬝ᵥ V = 0 ∧ ∃ p ∈ W Z,
    (∃ i j : Fin 4, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ |w i| ≤ H ∧ |w j| ≤ H ∧
      T ≤ |d j| * |p ⬝ᵥ V|) ∨
    (w ∈ box 4 H ∧ ∃ i j : Fin 4, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
      T ≤ (|d i| + |d j|) * |p ⬝ᵥ V|)

theorem Pair.heavy (h : Pair Z j i b c) (ht : |t| ≤ 1) :
    2 ≤ mass (normal j i b c t) := by
  rcases h.normal_unit t with hu|hu <;> exact W_mass (h.normal_inside ht) hu

theorem Pair.score_all (h : Pair Z j i b c) {w : Vec 4} {T : ℝ}
    (hb : b ≤ 1) (hc : c ≤ 1) (hw : w ∈ box 4 H)
    (hr : L c V i = t * L b V j) (ht : |t| ≤ 1)
    (he : enough b c t |L b V j| H) (hT : T ≤ 4*H) : score Z V w H T := by
  obtain ⟨p,hp,hl⟩ := h.best hb hc hr
  obtain ⟨m,hm,hmi,hm'⟩ := h.normal_weight t
  refine ⟨_,h.normal_inside ht,h.heavy ht,normal_orth hr,p,hp,.inr
    ⟨hw,i,m,h.slots.m_ne_k,hm,hmi.symm,?_⟩⟩
  rw [hm']
  apply hT.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (denom_pos ..)]
  have hW : 0 ≤ weight b c t := by unfold weight;positivity
  exact he.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hl hW)

theorem Pair.score_one (h : Pair Z j i b c) {w : Vec 4} {T : ℝ}
    (h1 : |w 1| ≤ H) (hi : |w i| ≤ H)
    (hv : |L c V i| ≤ |L b V j|) (hx : L b V j ≠ 0)
    (hl : T ≤ |L b V j - L c V i|) : score Z V w H T := by
  let t := L c V i / L b V j
  have ht : |t| ≤ 1 := by rwa [show t = _ / _ from rfl,abs_div,div_le_one (abs_pos.mpr hx)]
  obtain ⟨p,hp,he⟩ := h.diff_row V
  refine ⟨_,h.normal_inside ht,h.heavy ht,normal_orth (div_mul_cancel₀ _ hx).symm,p,hp,.inl ?_⟩
  rcases h.normal_unit t with hu|hu
  · exact ⟨i,1,h.slots.m_ne_k,h.slots.ik,h.slots.im.symm,hi,h1,by rwa [hu,one_mul,he]⟩
  exact ⟨1,i,h.slots.ik,h.slots.m_ne_k,h.slots.im,h1,hi,by rwa [hu,one_mul,he]⟩

