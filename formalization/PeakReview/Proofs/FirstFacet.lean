module

public import PeakReview.Proofs.Tangent

/-! Move in a free direction until the first additional inequality is tight. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Poly

variable {x y z : HVec n} {s : Simplex n} {w p q : Vec n} {i j k : Fin n} {a b : ℝ}

open Module Submodule

variable {P Q V W : List (HVec n)} {S T : Submodule ℝ (Vec n)} {f u v : HVec n} {r t : Vec n}

def bounded (P : List (HVec n)) (i : Fin n) :=
  ∀ r, feasible P r → r i = 0 → r = 0

theorem min_ratio (P : List (HVec n)) (c : HVec n → Prop) (g : HVec n → ℝ)
    (h : ∃ f ∈ P, c f) : ∃ f ∈ P, c f ∧ ∀ u ∈ P, c u → g f ≤ g u := by
  let A := P.toFinset.filter c
  have hh : A.Nonempty := by
    obtain ⟨f,hf,hc⟩ := h
    exact ⟨f,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf,hc⟩⟩
  obtain ⟨f,hf,hmin⟩ := Finset.exists_min_image A g hh
  obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hf
  exact ⟨f,List.mem_toFinset.mp hp,hc,fun u hu hv =>
    hmin u (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu,hv⟩)⟩

theorem hit (hb : bounded P i) (hp : feasible P p)
    (hr : r ∈ tight P p) (hi : r i = 0) (hn : r ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ feasible P (p+a • r) ∧ tight P (p+a • r) < tight P p := by
  have hu : ∃ f ∈ P, form f r < 0 := by
    by_contra! h
    exact hn (hb r h hi)
  obtain ⟨f,hf,ht,hm⟩ := min_ratio P (fun f => form f r < 0)
    (fun f => form f p / (-form f r)) hu
  have hc := neg_pos.mpr ht
  have hh : 0 < form f p := (hp f hf).lt_of_ne (fun he =>
    ht.ne (mem_tight.mp hr f hf he.symm))
  let a := form f p / (-form f r)
  have ha : 0 < a := div_pos hh hc
  have he : form f (p+a • r) = 0 := by
    rw [map_add,map_smul,smul_eq_mul]
    have h : a*(-form f r) = form f p := div_mul_cancel₀ _ hc.ne'
    linarith only [h]
  refine ⟨a,ha,?_,lt_of_le_not_ge ?_ ?_⟩
  · intro g hg
    rw [map_add,map_smul,smul_eq_mul]
    rcases lt_or_ge (form g r) 0 with hl|hl
    · have hv : a ≤ form g p / (-form g r) := hm g hg hl
      linarith only [(le_div_iff₀ (neg_pos.mpr hl)).mp hv]
    exact add_nonneg (hp _ hg) (mul_nonneg ha.le hl)
  · intro v hv
    refine mem_tight.mpr (fun g hg hg₀ => mem_tight.mp hv g hg ?_)
    rw [map_add,map_smul,hg₀,mem_tight.mp hr g hg hg₀,smul_zero,add_zero]
  exact fun h => ht.ne (mem_tight.mp (h hr) _ hf he)

theorem keeps_coord (p r : Vec n) (a : ℝ) (hr : r i = 0) : (p+a • r) i = p i := by
  rw [Pi.add_apply,Pi.smul_apply,hr,smul_zero,add_zero]

theorem opposite_hit (hb : bounded P i) (hp : feasible P p)
    (hr : r ∈ tight P p) (hi : r i = 0) (hn : r ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ feasible P (p-b • r) ∧ tight P (p-b • r) < tight P p := by
  simpa only [smul_neg,←sub_eq_add_neg] using
    hit hb hp ((tight P p).neg_mem hr) (by simp [hi]) (neg_ne_zero.mpr hn)

