module

public import PeakReview.Proofs.CoeffCorner

/-! The two remaining alternatives predict the same third observation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

namespace Bad

theorem Range.singleton (h : Range D q) (hp : p ∈ rows D q 1) : p = Loss.top D := by
  have ht := (abs_le.mp hp.2).1
  simp only [first,Loss.first,second,height,dotProduct,Fin.sum_univ_two,cons_val_zero,cons_val_one] at ht
  have he : 2*D ≤ p 0+p 1 := by
    apply le_of_mul_le_mul_right _ (div_pos (zero_lt_one.trans h.pos) h.Dpos)
    linarith [show D*(q/D) = q from mul_div_cancel₀ q h.Dpos.ne']
  have ha := (abs_le.mp (hp.1 0)).2
  have hb := (abs_le.mp (hp.1 1)).2
  ext i
  fin_cases i <;> change _ = D
  · change p 0=D;linarith
  change p 1=D;linarith

theorem Range.pop (h : Range D q) : populated (rows D q) := by
  intro i
  fin_cases i
  · exact ⟨_,h.members.1⟩
  exact ⟨_,h.members.2.2.2⟩

theorem Range.initial (h : Range D q) :
    rowsAt (prior 2 D) (coefficient 2 D) [0,first D q, second q] = rows D q := by
  have he := second_rows D (K := coefficient 2 D) (x := first D q)
    (by rw [coefficient_zero _ h.Dpos.le,sub_zero];exact h.unit) (second q)
  rw [coefficient_first h.Dpos.le h.unit,zero_add] at he
  exact he

theorem Range.input (h : Range D q) :
    coefficient 2 D [0,first D q, second q] = ![0,-D*(offset q+height q)] := by
  rw [coefficient_eq (by rw [h.initial];exact h.pop),h.initial]
  have hm := center_single h.members.2.2.2 (fun _ => h.singleton)
  have hz := center_full (S := rows D q 0) (fun _ hp => hp.1) h.members.1 h.members.2.1
  ext i
  fin_cases i
  · change -(center (rows D q 0) ⬝ᵥ second q) = 0
    rw [hz,zero_dotProduct,neg_zero]
  change -(center (rows D q 1) ⬝ᵥ second q) = -D*(offset q+height q)
  rw [hm];simp [Loss.top,second,dotProduct,Fin.sum_univ_two];ring

def file (D q : ℝ) := rowsAt (prior 2 D) (coefficient 2 D)
  [0,first D q, second q, third D q]

theorem Range.final (h : Range D q) :
    alt D q ∈ file D q 0 ∧ -Loss.line D ∈ file D q 0 ∧ Loss.top D ∈ file D q 1 := by
  have hf : file D q = update (rows D q) (second q)
      ![1+D*(height q-offset q),-1+D*(offset q+height q)] := by
    rw [file,show [0,first D q,second q,third D q] =
      [0,first D q,second q] ++ [third D q] by rfl,rows_snoc _ _ (by simp),h.initial,h.input,
      show third D q - ![0,-D*(offset q+height q)] =
        ![1+D*(height q-offset q),-1+D*(offset q+height q)] by
          ext j;fin_cases j <;> simp [third]]
    rfl
  obtain ⟨_,hm,hp,ht⟩ := h.members
  rw [hf]
  refine ⟨⟨hp,?_⟩,⟨hm,?_⟩,⟨ht,?_⟩⟩ <;>
    simp [second,Loss.line,Loss.top,alt,offset,dotProduct,Fin.sum_univ_two,abs_le] <;>
    constructor <;> linarith

theorem Range.value (h : Range D q) :
    test D q = 1+ D + D^2*(height q-offset q)+D*ratio q := by
  have hq := h.pos
  unfold test P offset ratio height
  field_simp
  ring

