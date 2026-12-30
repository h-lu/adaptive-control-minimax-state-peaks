module

public import PeakReview.Proofs.MixedSource

/-! An actual strict mixed violation passes every surviving-node guard. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

variable {p : Mix} {D : ℕ} {i : Fin 12} {c₀ : Cell 6}

namespace E4

local notation "N₀" => mScale

namespace Stage
variable {W : Stage}

namespace Valid
variable (H : W.Valid p)
include H

theorem q_low : 0 ≤ W.q' ∧ (W.q':ℝ) ≤ N₀*p.q := by
  have hl := H.hq.1.trans (le_max_left W.q W.r.lo)
  have hr := H.hr.2.1.trans (mul_le_mul_of_nonneg_left H.domain.2.2.2.2.1 (num mpos).le)
  have hh : ((max W.q W.r.lo:ℤ):ℝ) ≤ N₀*p.q := by rw [Int.cast_max];exact max_le H.hq.2 hr
  unfold q'
  split
  · next hd =>
    rw [Int.cast_max]
    have hq₀ := H.domain.2.2.1.1
    exact ⟨hl.trans (le_max_left ..),max_le hh (length_low (by linarith only [hq₀])
      ((regions H.domain).2.2.1 hd) H.radius_hi mpos)⟩
  exact ⟨hl,hh⟩

theorem radius_guard : W.d ≠ 1 ∨ 14*N₀ ≤ 3*W.R := by
  by_cases hd : W.d = 1
  · right
    have ht := large_sum H.domain ((regions H.domain).2.2.1 hd)
    have hh : 14*(N₀:ℝ) ≤ 3*W.R := by
      linarith only [mul_le_mul_of_nonneg_left ht (num mpos).le,H.radius_hi]
    exact_mod_cast hh
  exact .inl hd

theorem F_hi : (N₀:ℝ)*p.F ≤ W.F := by
  obtain ⟨ha,hb,_,hg,_,_,_,_,_,hf,_,ht,_⟩ := H.domain
  refine min_up ((mul_le_mul_of_nonneg_left hf (num mpos).le).trans
    (diff_up H.radius_hi H.hr.2.1)) ?_
  exact (mul_le_mul_of_nonneg_left ht (num mpos).le).trans
    (central_up mpos mpos H.hv H.hz H.determinant.2.det
      (by linarith only [ha.2]) (by linarith only [hb.2]) (by linarith only [hg])
      (comp_half mpos H.ha.2.1) (comp_half mpos H.hb.2.1) (comp_half mpos H.hg.2.1))

theorem G_hi : (N₀:ℝ)*p.G ≤ W.G ∧ (N₀:ℝ)*p.G ≤ W.G' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hs,ht,_⟩ := H.domain
  have hh := (mul_le_mul_of_nonneg_left (hs.trans ht) (num mpos).le).trans H.center
  exact ⟨hh,min_up hh ((mul_le_mul_of_nonneg_left hs (num mpos).le).trans H.other_hi)⟩

theorem F'_hi : (N₀:ℝ)*p.F ≤ W.F' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := H.domain
  exact min_up H.F_hi ((mul_le_mul_of_nonneg_left hf (num mpos).le).trans H.half_bias.2.1)

theorem reject (hv : ¬mixGoal p) (hf : (N₀:ℝ)*p.F ≤ m) (hg : (N₀:ℝ)*p.G ≤ g) :
    W.pass m g = false := by
  by_contra! ht
  exact hv (mixAcceptance W.d p H.domain W.a W.b W.g m g W.r.lo W.q' H.ha H.hb
    H.ha' H.hb' H.hg H.hg' hf hg H.hr.2.1 H.q_low.1 H.q_low.2 (Bool.eq_true_of_not_eq_false ht))

theorem survives (hv : ¬mixGoal p) : W.finish = some W.cell := by
  have hlast : W.d ≠ 0 ∨ W.pass (min W.F' W.bounds.bias) W.G' = false := by
    by_cases hd : W.d = 0
    · have hl := (mul_le_mul_of_nonneg_left ((regions H.domain).2.2.2 hd)
        (num mpos).le).trans H.half_bias.2.2
      exact .inr (H.reject hv (min_up H.F'_hi hl) H.G_hi.2)
    exact .inl hd
  simp only [finish,guard,H.determinant.1,H.radius_guard,H.reject hv H.F_hi H.G_hi.1,
    H.reject hv H.F_hi H.G_hi.2,H.reject hv H.F'_hi H.G_hi.2,H.half_bias.1,hlast,
    Bool.not_false,↓reduceIte]
  rfl

