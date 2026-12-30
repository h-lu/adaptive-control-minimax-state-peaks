module

public import PeakReview.Proofs.Alignment

/-! Eliminating the second coordinate while keeping the signed response. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

theorem row_pair {A B X Y M N C J G : ℝ} (hn : 0 < |N|) (hσ : |σ| = 1)
    (he : A*(σ*(X-M*(Y/N))) ≤ (f-2*a)* |σ*(X-M*(Y/N))|)
    (hc : |C-(A*X+B*Y)| ≤ q)
    (hp : |X-(A*M+B*N)| ≤ 1+L-f* |M|-e* |N|)
    (hg : (f-2*a)* |X-M*(Y/N)| ≤ (f-2*a)*(|M| * |Y/N|-|X|)-2*G)
    (hj : |C| ≤ q+f* |X|+e* |Y|-2*max (a* |X|) J) :
    σ*C ≤ q+(1+L-2*a* |M|+σ*sign (X*Y*N)* |X|)* |Y|/(2* |N|)-
      max 0 (J-a* |X|)-G := by
  have hn' := abs_pos.mp hn
  let r := Y/N
  have hr : r*N=Y := div_mul_cancel₀ _ hn'
  have h₁ : σ*(C-(A*X+B*Y)) ≤ q :=
    (le_abs_self _).trans (by rw [abs_mul,hσ,one_mul];exact hc)
  have h₂ : (-σ*r)*(X-(A*M+B*N)) ≤ |r| *(1+L-f* |M|-e* |N|) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_neg,hσ,one_mul]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  have h₃ : σ*C ≤ |C| := (le_abs_self _).trans (by rw [abs_mul,hσ,one_mul])
  have h₄ : max (a* |X|) J = a* |X|+max 0 (J-a* |X|) := by
    rw [add_max,add_zero,add_sub_cancel]
  rw [h₄] at hj
  have h₅ : |r| * |N| = |Y| := by rw [←abs_mul,hr]
  rw [abs_mul,hσ,one_mul] at he
  have h₆ : (1+L-2*a* |M|+σ*sign (X*Y*N)* |X|)* |Y|/(2* |N|) =
      (1+L-2*a* |M|+σ*sign (X*Y*N)* |X|)* |r|/2 := by
    unfold r
    rw [abs_div]
    ring
  rw [h₆]
  have h₇ : r*X = sign (X*Y*N)* |X| * |r| := product_dir hn'
  change A*(σ*(X-M*r)) ≤ (f-2*a)* |X-M*r| at he
  change (f-2*a)* |X-M*r| ≤ (f-2*a)*(|M| * |r|-|X|)-2*G at hg
  linarith only [h₁,h₂,h₃,hj,he,hg,congrArg (fun x => σ*x) h₇,
    congrArg (fun x => e*x) h₅,congrArg (fun x => σ*B*x) hr]

theorem Data.signed (h : Data p) (hn : 0 < p.nMag)
    (ha : 1/2 ≤ p.a ∨ oriented p.D p.pre p.z (p.radAt p.t) p.i) (hσ : |σ|=1) :
    let b := p.z p.i*p.z p.j*(p.D*p.pre p.j)
    let gain₀ := if 1/2 ≤ p.a ∧ b*(p.D*p.pre p.i) < 0 then (2*p.a-1)*p.s else 0
    σ*(p.after p.i/p.D) ≤ 1/p.D+(1+p.L-2*p.a*p.m+σ*sign b*p.s)*p.v/(2*p.nMag)
      - max 0 (p.b*p.v-p.a*p.s)-gain₀ := by
  obtain ⟨d,hd,he⟩ := h.edge (σ*(p.z p.i-p.D*p.pre p.i*(p.z p.j/(p.D*p.pre p.j))))
  have hc := h.clip
  rw [Trial.U,←abs_of_pos h.pos,←abs_div,abs_of_pos h.pos] at hc
  exact row_pair hn hσ he (h.current hd) (h.previous_strip hn hd)
    (alignment h.f01.2 hn (ha.imp_right fun ho => ⟨ho.1,ho.2.2.2.2.1⟩)) hc

theorem coeffData : Claim.coeffData := by
  intro p hp
  have h := data hp
  exact ⟨h.bal,h.clip,h.transverse,h.support.2,h.prev,h.prev',
    h.prefix.aux (Nat.le_succ p.t) p.i,h.prefix.aux' (Nat.le_succ p.t) p.i,
    fun hn _ ha _ hσ => h.signed hn ha hσ⟩

