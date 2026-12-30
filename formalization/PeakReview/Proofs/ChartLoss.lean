module

public import PeakReview.Proofs.ChartCharge

/-! Every permitted loss respects the nearer endpoint distance of the normalized pair. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

namespace Chart

variable {v : Chart} {g : ZoneFamily} {l : Fin 2} {r w : ℝ}

open Slice

theorem permitted {a : Bool} (ha : a = true → (v.key g l).allowAlt = true) : a = false ∨ v.order = 2 := by
  cases a
  · exact .inl rfl
  have ht := ha rfl
  simp [SecKey.allowAlt,key] at ht
  exact .inr ht.1

theorem lower (h : Bounds v) (hk : 0 < v.k) (hn : (v.interval r).Nonempty)
    (hf : t ∈ v.smaller r) (he : v.data.response l = |r|) (g : ZoneFamily)
    (alt : Bool) (ha : alt = true → (v.key g l).allowAlt = true) :
    sectionLoss (v.key g l) v.data alt ≤ rad (v.interval r) - |t-mid (v.interval r)| := by
  rw [loss_eq hk]
  rcases show v.order = 0 ∨ v.order = 1 ∨ v.order = 2 by omega with ho|ho|ho
  · obtain ⟨h₁,h₂,h₃⟩ := order_zero h hk ho
    rw [interval,swap] at hn ⊢
    rw [smaller,swap] at hf
    have hl := loss h₁ h₂ hn hf (basic _ _ _ (u_gap v))
      (basic _ _ _ (show v.diff ≤ v.u+|v.a| from (v_gap h.u₀).trans_eq (add_comm ..)))
    rw [h₃] at hl
    rw [debit_zero ho]
    split <;> linarith only [hl]
  · obtain ⟨h₁,h₂,h₃⟩ := order_one h hk ho
    have hl := loss h₁ h₂ hn hf (drops_one h.u₀ g (by omega) he) (basic _ _ _ (v_gap h.u₀))
    have hc := (permitted ha).resolve_right (by omega)
    rw [hc,←h₃]
    simp only [Bool.false_eq_true,ite_false]
    exact le_trans (le_of_eq (by ring)) hl
  obtain ⟨h₁,h₂,h₃⟩ := order_two h hk ho
  rw [interval,last] at hn ⊢
  rw [smaller,last] at hf
  have hu := drops_one h.u₀ g (by omega : v.order ≠ 0) he
  rw [add_comm v.k v.p,add_comm v.u v.diff] at hu
  have hl := loss h₁ h₂ hn hf hu (basic _ _ _ (u_gap v))
  rw [←h₃]
  split
  · linarith only [hl]
  linarith only [hl,mul_nonpos_of_nonneg_of_nonpos (debit_nonneg v g l) h₂]

theorem relax (h : Bounds v) (hk : 0 < v.k) (g : ZoneFamily) (l : Fin 2)
    (alt : Bool) : sectionGap (v.key g l) v.data alt ≤ relaxedGap (v.key g l) v.data := by
  have ha : 0 ≤ v.data.α (v.key g l) := by
    rw [SectionData.α,(alpha h.u₀ g l).1,beta hk]
    split;exact abs_nonneg _;exact h.b
  unfold sectionGap relaxedGap
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ ha
  apply add_le_add _ le_rfl
  rw [sectionLoss,eta]
  have hl : 0 ≤ (v.key g l).atResponse v.data l (v.data.response l) 2 := debit_nonneg ..
  have hη : 0 ≤ v.η := div_nonneg (abs_nonneg _) h.p.le
  change (if alt then (v.diff-v.debit g l)*v.x/v.p+v.data.b*v.η
    else v.diff*v.x/v.p+(v.data.b-v.debit g l/v.k)*v.η) ≤ v.diff*v.x/v.p+v.data.b*v.η
  split
  · exact add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self _ hl) h.x) h.p.le) le_rfl
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sub_le_self _ (div_nonneg hl hk.le)) hη)

