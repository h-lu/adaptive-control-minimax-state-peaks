module

public import PeakReview.Proofs.Levels

/-! The normalized finite limit is a singleton defined by an effective unary sign formula. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Logic

open Attainable Attainable.QE

/-- The free variable is the proposed limit. The bound variables, from outside
to inside, are the tolerance, the threshold, the radius and the value. -/
def tailD (d : DNF) : DNF :=
  allD (impD (ltD [] (varS 0)) (exD (allD (impD (ltD (varS 1) (varS 0))
    (allD (impD d
      (andD (ltD (negS (varS 3)) (subS (varS 0) (varS 4)))
        (ltD (subS (varS 0) (varS 4)) (varS 3)))))))))

@[fun_prop] theorem pr_tailD : Primrec tailD := by
  unfold tailD;fun_prop

def limitD (n T : ℕ) := tailD (graph n T (varS 1) (varS 0))

@[fun_prop] theorem pr_limit : Primrec (fun t : ℕ × ℕ => limitD t.1 t.2) := by
  unfold limitD;fun_prop

theorem sat_limit (hn : 1 ≤ n) (T : ℕ) (c : ℝ) :
    Sat [c] (limitD n T) ↔ Tendsto (val n T) atTop (𝓝 c) := by
  simp only [limitD,tailD,sat_all,sat_imp,sat_ex,sat_lt,sat_and,sat_graph hn,
    val_neg,val_sub,val_var,val_nil,List.getD_cons_zero,List.getD_cons_succ,
    ←abs_lt,Metric.tendsto_nhds,Real.dist_eq]
  constructor
  · intro h ε he
    obtain ⟨d,hd⟩ := h ε he
    filter_upwards [eventually_gt_atTop d,eventually_gt_atTop (0:ℝ)] with D hd' hD
    exact hd D hd' _ ⟨hD,rfl⟩
  intro h ε he
  obtain ⟨d,hd⟩ := eventually_atTop.1 (h ε he)
  refine ⟨d,?_⟩
  rintro D hD _ ⟨_,rfl⟩
  exact hd D hD.le

theorem singleton_atom (d : DNF) (c : ℝ) (hs : ∀ x, Sat [x] d ↔ x = c) :
    ∃ p : Poly, (∃ x, polyValue p [x] ≠ 0) ∧ polyValue p [c] = 0 := by
  obtain ⟨g,hg,ha⟩ := (hs c).mpr rfl
  by_contra he
  have hp (p : Poly) : ∀ᶠ x in 𝓝 c,
      SignType.sign (polyValue p [x]) = SignType.sign (polyValue p [c]) := by
    by_cases h : polyValue p [c] = 0
    · exact Eventually.of_forall fun x => congrArg SignType.sign
        ((by_contra fun hx => he ⟨p,⟨x,hx⟩,h⟩ : polyValue p [x] = 0).trans h.symm)
    let f := readU [] (liftU p)
    have hne : f.eval c ≠ 0 := by rwa [show f = _ from rfl,eval_lift]
    have hc := (continuousAt_sign_of_ne_zero hne).tendsto.comp
      (f.continuous.tendsto c)
    rw [nhds_discrete SignType,tendsto_pure] at hc
    simpa only [Function.comp_apply,f,eval_lift] using hc
  have ht : ∀ᶠ x : ℝ in 𝓝 c, ∀ t ∈ g,
      SignType.sign (polyValue t.1 [x]) = SignType.sign (polyValue t.1 [c]) :=
    for_list fun t _ => hp t.1
  obtain ⟨x,hx,hxc⟩ := ((ht.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi c))).and
    eventually_mem_nhdsWithin).exists
  exact (show c < x from hxc).ne' ((hs x).mp ⟨g,hg,fun t ht => by dsimp only;rw [hx t ht];exact ha t ht⟩)

