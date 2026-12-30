module

public import PeakReview.Proofs.IntegerRoot

/-! Rational isolation with a single positive denominator on both endpoints. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Logic

open Attainable Attainable.QE

open Polynomial Set

theorem same_denominator (l u : ℚ) : ∃ a b : ℤ, ∃ d : ℕ,
    a / ((d:ℝ)+1) = l ∧ b / ((d:ℝ)+1) = u := by
  refine ⟨l.num * u.den,u.num * l.den,l.den * u.den - 1,?_⟩
  have h : ((l.den * u.den - 1 : ℕ):ℝ) + 1 = (l.den:ℝ) * u.den := by
    exact_mod_cast Nat.sub_add_cancel (Nat.mul_pos l.den_pos u.den_pos)
  rw [h,Rat.cast_def,Rat.cast_def]
  have hl : 0 < (l.den:ℝ) := by exact_mod_cast l.den_pos
  have hu : 0 < (u.den:ℝ) := by exact_mod_cast u.den_pos
  push_cast
  constructor <;> field_simp

theorem rational_interval (c : ℝ) {s : Set ℝ} (hs : s ∈ 𝓝 c) :
    ∃ a b : ℤ, ∃ d : ℕ,
      let I := Ioo (a / ((d:ℝ)+1)) (b / ((d:ℝ)+1))
      c ∈ I ∧ I ⊆ s := by
  obtain ⟨l,u,⟨hl,hu⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨r,hlr,hr⟩ := exists_rat_btwn hl
  obtain ⟨t,ht,htu⟩ := exists_rat_btwn hu
  obtain ⟨a,b,d,ha,hb⟩ := same_denominator r t
  refine ⟨a,b,d,?_⟩
  dsimp only
  rw [ha,hb]
  exact ⟨⟨hr,ht⟩,(Ioo_subset_Ioo hlr.le htu.le).trans hi⟩

theorem isolate (p : ℤ[X]) {c : ℝ} (hne : ∃ x : ℝ, aeval x p ≠ 0)
    (hc : aeval c p = 0) : ∃ k, specifies k c := by
  let P := p.map (algebraMap ℤ ℝ)
  have he (x : ℝ) : P.eval x = aeval x p := by rw [aeval_def];exact eval_map _ _
  obtain ⟨x,hx⟩ := hne
  have hp : P ≠ 0 := fun hh => hx (by rw [←he,hh,eval_zero])
  let s := (↑(zeros P) : Set ℝ) \ {c}
  have h : sᶜ ∈ 𝓝 c :=
    ((zeros P).finite_toSet.sdiff.isClosed).isOpen_compl.mem_nhds
      (show c ∈ sᶜ from fun hm => hm.2 rfl)
  obtain ⟨a,b,d,hd,hsub⟩ := rational_interval c h
  obtain ⟨l,hl⟩ := horner_form p
  refine ⟨(l,a,b,d),⟨x,by rw [hl];exact hx⟩,hd,(hl _).trans hc,?_⟩
  intro z hz h0
  by_contra hne
  exact hsub hz ⟨mem_zeros.mpr ⟨hp,(he z).trans ((hl z).symm.trans h0)⟩,hne⟩

theorem value_code (hn : 1 ≤ n) (T : ℕ) :
    ∃ k c, Tendsto (val n T) atTop (𝓝 c) ∧ specifies k c := by
  obtain ⟨c,hc⟩ := value_limit hn T
  obtain ⟨p,hp,h⟩ := limit_poly hn T hc
  obtain ⟨k,hk⟩ := isolate p hp h
  exact ⟨k,c,hc,hk⟩

