module

public import PeakReview.Proofs.EndpointRegion

/-! Break ties of any finite family of base forms while keeping all strict signs and all closed constraints. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

open Poly

variable {z : SecKey} {w : SectionData} {b : SecBase} {i : Fin 2}
  {p q u : Vec 5} {C D : DomainCell 5} {L K : List LF} {f g lo hi : LF} {r : RowRange}

def strict (L : List LF) (p : Vec 5) := ∀ f ∈ L, 0 < form f p

theorem throughout {α : Type} {l : Filter α} {P : LF → α → Prop} (L : List LF)
    (h : ∀ f ∈ L, ∀ᶠ x in l, P f x) : ∀ᶠ x in l, ∀ f ∈ L, P f x := by
  have hf : {x : LF | x ∈ L}.Finite := L.finite_toSet
  exact (hf.eventually_all (p := P)).mpr h

theorem eventually_strict (h : strict L p) : ∀ᶠ y in 𝓝 p, strict L y := by
  apply throughout (P := fun f x => 0 < form f x) L
  intro f hf
  exact (form f).continuous_of_finiteDimensional.continuousAt.eventually
    (lt_mem_nhds (h f hf))

theorem away (h : strict L p) (K : List LF) :
    ∃ y : Vec 5, strict L y ∧ ∀ f ∈ K, f ≠ 0 → form f y ≠ 0 := by
  induction K with
  | nil => exact ⟨p,h,by simp⟩
  | cons f K ih =>
    obtain ⟨y,hy,hK⟩ := ih
    by_cases hf : f = 0
    · exact ⟨y,hy,fun g hg hn => hK g ((List.mem_cons.mp hg).resolve_left
        (fun he => hn (he.trans hf))) hn⟩
    by_cases hz : form f y = 0
    · obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by
        by_contra! hn
        exact hf (funext hn)
      let v := Poly.realVec (atom i)
      have hv : form f v ≠ 0 := by
        change form f (realVec (atom i)) ≠ 0
        rw [Poly.value]
        change form (atom i) (realVec f) ≠ 0
        rw [at_atom,realVec_at]
        exact_mod_cast hi
      have ht : Tendsto (fun t : ℝ => y+t • v) (𝓝[>] 0) (𝓝 y) := by
        simpa using (tendsto_const_nhds (x := y) |>.add
          ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).smul_const v))
      have hu : ∀ᶠ z in 𝓝 y, ∀ g ∈ K, g ≠ 0 → form g z ≠ 0 := by
        apply throughout (P := fun g z => g ≠ 0 → form g z ≠ 0) K
        intro g hg
        by_cases h' : g = 0
        · simp [h']
        filter_upwards [(form g).continuous_of_finiteDimensional.continuousAt.eventually
          (eventually_ne_nhds (hK g hg h'))] with z hne _
        exact hne
      obtain ⟨t,h₁,h₂,h₃⟩ := ((ht.eventually (eventually_strict hy)).and
        ((ht.eventually hu).and self_mem_nhdsWithin)).exists
      change 0 < t at h₃
      refine ⟨_,h₁,?_⟩
      intro g hg hn
      rcases List.mem_cons.mp hg with rfl|hg
      · rw [map_add,hz,zero_add,map_smul,smul_eq_mul]
        exact mul_ne_zero h₃.ne' hv
      exact h₂ g hg hn
    exact ⟨y,hy,fun g hg hn => (List.mem_cons.mp hg).elim (fun e => e.symm ▸ hz)
      (fun h => hK g h hn)⟩

theorem strict_add (h : feasible L p) (hu : strict L u) {t : ℝ} (ht : 0 < t) :
    strict L (p+t • u) := by
  intro f hf
  rw [map_add,map_smul,smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (h f hf) (mul_pos ht (hu f hf))

def diffs (K : List LF) := K.flatMap fun f => K.map fun g => g-f

structure Refines (K : List LF) (p q : Vec 5) : Prop where
  strict : ∀ f ∈ K, ∀ g ∈ K, form f p < form g p → form f q < form g q
  unique : ∀ f ∈ K, ∀ g ∈ K, form f q = form g q → f = g

theorem Refines.weaken (h : Refines K p q) (hf : f ∈ K) (hg : g ∈ K)
    (ht : form f q ≤ form g q) : form f p ≤ form g p :=
  le_of_not_gt fun hn => ht.not_gt (h.strict _ hg _ hf hn)

theorem refine_order (h : feasible L p) (hu : strict L u) (K : List LF) :
    ∃ q, strict L q ∧ Refines K p q := by
  obtain ⟨v,hv,hz⟩ := away hu (diffs K)
  have hh : ∀ᶠ y in 𝓝 p, ∀ f ∈ K, ∀ g ∈ K, form f p < form g p → form f y < form g y := by
    apply throughout (P := fun f y => ∀ g ∈ K, form f p < form g p → form f y < form g y) K
    intro f _
    apply throughout (P := fun g y => form f p < form g p → form f y < form g y) K
    intro g _
    by_cases hl : form f p < form g p
    · filter_upwards [(isOpen_lt (form f).continuous_of_finiteDimensional
        (form g).continuous_of_finiteDimensional).eventually_mem (x := p) hl] with y he _
      exact he
    simp [hl]
  have ht : Tendsto (fun t : ℝ => p+t • v) (𝓝[>] 0) (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p) |>.add
      ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).smul_const v))
  obtain ⟨t,he,ht'⟩ := ((ht.eventually hh).and self_mem_nhdsWithin).exists
  change 0 < t at ht'
  refine ⟨_,strict_add h hv ht',he,?_⟩
  intro f hf g hg heq
  rcases lt_trichotomy (form f p) (form g p) with hl|hl|hl
  · exact ((he f hf g hg hl).ne heq).elim
  · by_contra hn
    apply hz (g-f) (List.mem_flatMap.mpr ⟨f,hf,List.mem_map.mpr ⟨g,hg,rfl⟩⟩)
      (sub_ne_zero.mpr (Ne.symm hn))
    rw [map_add,map_add,map_smul,map_smul,hl,smul_eq_mul,smul_eq_mul] at heq
    rw [form_sub,sub_eq_zero]
    exact (mul_left_cancel₀ ht'.ne' (add_left_cancel heq)).symm
  exact ((he g hg f hf hl).ne heq.symm).elim

