module

public import PeakReview.Proofs.SecLeafCode

/-! Recover signed coefficients by rounding at the chosen digit and reducing the resulting integer modulo the base. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

variable {f : Poly5} {e : Expn 5} {a : TermZ 5}

def digit (t : ℤ) (e : Expn 5) : ℤ :=
  let p := (base : ℤ)^spot e
  ((2*t+p)/(2*p)+(2^95)) % (base : ℤ) - 2^95

theorem read_digit {t u v c : ℤ}
    (ht : t = u + (base : ℤ)^spot e * (c+(base : ℤ)*v))
    (hu : 2*u.natAbs < base^spot e) (hc : 2*c.natAbs < base) :
    digit t e = c := by
  let p := (base : ℤ)^spot e
  have hp : 0 < p := by unfold p base; positivity
  have h : 2*|u| < p := by
    change 2*|u| < (base : ℤ)^spot e
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hu
  have h₁ : 0 ≤ 2*u+p := by linarith [neg_le_abs u]
  have h₂ : 2*u+p < 2*p := by linarith [le_abs_self u]
  have h₃ : 2*|c| < (base : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hc
  have h₄ : (base : ℤ) = 2*(2^95) := by decide
  have h₅ : 0 ≤ c+2^95 := by linarith [neg_le_abs c]
  have h₆ : c+2^95 < (base : ℤ) := by linarith [le_abs_self c]
  change ((2*t+p)/(2*p)+(2^95))%(base : ℤ) - 2^95 = c
  have he : 2*t+p = 2*u+p+2*p*(c+base*v) := by rw [ht]; unfold p; ring
  rw [he,Int.add_mul_ediv_left _ _ (by positivity),Int.ediv_eq_zero_of_lt h₁ h₂,
    zero_add,add_right_comm c,Int.add_mul_emod_self_left,Int.emod_eq_of_lt h₅ h₆,add_sub_cancel_right]

theorem same_power (a b : Expn 5) : samePower a b = true ↔ a = b := by
  rw [samePower,beq_iff_eq,List.ofFn_injective.eq_iff]

theorem absent_sum {l : List (TermZ 5)} (h : e ∉ l.map Prod.fst) :
    (l.map fun a => if samePower a.1 e then a.2 else 0).sum = 0 := by
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  exact ite_eq_right fun he => h (List.mem_map.mpr ⟨b,hb,(same_power ..).mp he⟩)

theorem exact_coeff (hf : ok f) (ha : a ∈ f.terms) : f.coeff a.1 = a.2 := by
  let t := f.terms.erase a
  have ht : f.terms.Perm (a::t) := List.perm_cons_erase ha
  have hn : a.1 ∉ t.map Prod.fst :=
    (List.nodup_cons.mp (show (a.1::t.map Prod.fst).Nodup from
      ((ht.map Prod.fst).nodup_iff).mp hf.2.1)).1
  unfold SP.coeff
  rw [(ht.map _).sum_eq,List.map_cons,List.sum_cons,absent_sum hn,add_zero]
  exact ite_eq_left ((same_power ..).mpr rfl)

theorem is_present (hf : ok f) : e ∈ f.terms.map Prod.fst ↔ f.coeff e ≠ 0 := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    rw [exact_coeff hf ha]
    exact hf.2.2 a ha
  exact fun h => by_contra fun hn => h (absent_sum hn)

theorem coeff_eq (hf : ok f) (he : e ∈ powers) :
    digit (packed f) e = f.coeff e := by
  have hg := good hf.1 hf.2 (by decide)
  by_cases hp : e ∈ f.terms.map Prod.fst
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    rw [exact_coeff hf ha]
    obtain ⟨u,v,ht,hu,hc⟩ := hg.extract ha
    rw [index_eq] at ht hu
    exact read_digit ht hu hc
  have hn (a) (ha : a ∈ f.terms) : index places a.1 ≠ index places e := by
    intro hh
    exact hp (List.mem_map.mpr ⟨a,ha,unique (hf.1.degree _ ha (hf.2.2 _ ha))
      (homogeneous he) hh⟩)
  obtain ⟨u,v,ht,hu⟩ := separated hg.positive hn
  have hw := small_lower hg.small hu
  rw [index_eq] at ht hw
  rw [show f.coeff e = 0 from absent_sum hp]
  apply read_digit (v := v) _ hw (by decide)
  change code base places f.terms = _
  rw [ht,pow_succ,zero_add,mul_assoc]

