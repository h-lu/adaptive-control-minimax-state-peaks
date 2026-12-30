module

public import PeakReview.Proofs.ExposedFace

/-! Subtract a maximal nonnegative multiple of the apex to reach an enumerated facet. -/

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

theorem level_zero (p r : Vec n) (hi : 0 < r i) : (p - (p i/r i) • r) i = 0 := by
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hi.ne',sub_self]

theorem Face.separates (H : Face i P V W S) (E : Essential i S P Q)
    (hd : 1 < finrank ℝ S) (hu : u ∈ W) :
    ∃ f ∈ Q, 0 < form f (realVec u) := by
  obtain ⟨r,hr,hi,hn⟩ := direction hd i
  have hx : ∃ f ∈ Q, form f r < 0 := by
    by_contra! h
    exact hn (H.solid.compact _ (E.force r hr hi.ge h) hi)
  obtain ⟨f,hf,_⟩ := hx
  obtain ⟨q,hq,hq₀,rfl⟩ := H.witness
  have hv := H.solid.height (H.in_list hu)
  have hs := H.in_span hu
  by_contra! h
  have hz (g) (hg : g ∈ Q) : form g (realVec u) = 0 :=
    le_antisymm (h g hg) (H.solid.admissible _ (H.in_list hu) _ (E.sub hg))
  have he := level_zero q _ hv
  have hh : feasible Q (q - (q i/realVec u i) • realVec u) := by
    intro g hg
    rw [map_sub,map_smul,hz g hg,smul_zero,sub_zero]
    exact hq g (E.sub hg)
  have h₀ := H.solid.compact _ (E.force _ ((tight P q).sub_mem (self_mem ..)
    ((tight P q).smul_mem _ hs)) he.ge hh) he
  have h₁ := congrArg (form f) h₀
  rw [map_sub,map_smul,hz f hf,smul_zero,sub_zero,map_zero] at h₁
  exact (E.strict hq hf).ne' h₁

theorem Face.subtract (H : Face i P V W S) (E : Essential i S P Q)
    (hd : 1 < finrank ℝ S) (hu : u ∈ W) (hp : feasible P p) (hs : p ∈ S) :
    ∃ f ∈ Q, 0 < form f (realVec u) ∧
    ∃ a : ℝ, 0 ≤ a ∧ feasible P (p-a • realVec u) ∧ 0 ≤ (p-a • realVec u) i ∧
      p-a • realVec u ∈ S ⊓ LinearMap.ker (form f) := by
  obtain ⟨f,hf,hpos,hmin⟩ := min_ratio Q (fun f => 0 < form f (realVec u))
    (fun f => form f p / form f (realVec u)) (H.separates E hd hu)
  let a := form f p / form f (realVec u)
  have ha : 0 ≤ a := div_nonneg (hp f (E.sub hf)) hpos.le
  have he : form f (p-a • realVec u) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hpos.ne',sub_self]
  have hm (b : ℝ) (hb : b ≤ a) : feasible Q (p-b • realVec u) := by
    intro g hg
    rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
    rcases (H.solid.admissible _ (H.in_list hu) _ (E.sub hg)).eq_or_lt with hg₀|hg₀
    · rw [←hg₀,mul_zero];exact hp _ (E.sub hg)
    exact (le_div_iff₀ hg₀).mp (hb.trans (hmin g hg hg₀))
  have hh (b : ℝ) : p-b • realVec u ∈ S := S.sub_mem hs (S.smul_mem _ (H.in_span hu))
  have hi : 0 ≤ (p-a • realVec u) i := by
    have hv := H.solid.height (H.in_list hu)
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_nonneg,←le_div_iff₀ hv]
    by_contra! hlt
    have h₀ := level_zero p _ hv
    have hz := H.solid.compact _ (E.force _ (hh _) h₀.ge (hm _ hlt.le)) h₀
    have h₁ := congrArg (form f) hz
    rw [map_sub,map_smul,smul_eq_mul,map_zero,sub_eq_zero] at h₁
    exact (lt_div_iff₀ hpos).mp hlt |>.ne h₁.symm
  exact ⟨f,hf,hpos,a,ha,E.force _ (hh _) hi (hm _ le_rfl),hi,hh a,he⟩

