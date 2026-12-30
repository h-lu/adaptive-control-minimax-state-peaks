module

public import PeakReview.Proofs.Isolate

/-! Exact sign tests for the Horner code and rational isolation conditions. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Logic

open Attainable Attainable.QE

def hornerS (l : List ℤ) : Poly :=
  l.foldr (fun a r => constS (a,0) ++ mulS (varS 0) r) []

def rootD (k : RootCode) : DNF :=
  andD (ltD (constS (k.2.1,k.2.2.2)) (varS 0))
    (andD (ltD (varS 0) (constS (k.2.2.1,k.2.2.2))) (eqD (hornerS k.1) []))

def uniqueD (d : DNF) : DNF :=
  andD d (allD (impD d (eqD (varS 0) (varS 1))))

def specifiesD (k : RootCode) : DNF :=
  andD (exD (notD (eqD (hornerS k.1) []))) (uniqueD (rootD k))

@[fun_prop] theorem pr_unique : Primrec uniqueD := by unfold uniqueD;fun_prop

@[fun_prop] theorem pr_horner : Primrec hornerS := by unfold hornerS;fun_prop
@[fun_prop] theorem pr_root : Primrec rootD := by unfold rootD;fun_prop
theorem pr_both {α : Type} [Primcodable α] {f g : α → DNF}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun k => andD (f k) (g k)) :=
  pr_andD.comp (hf.pair hg)

@[fun_prop] theorem pr_specifies : Primrec specifiesD := by
  unfold specifiesD
  apply pr_both
  · apply pr_exD.comp
    apply pr_notD.comp
    fun_prop
  exact pr_unique.comp pr_root

theorem val_horner (l : List ℤ) (x : ℝ) (y : List ℝ) :
    polyValue (hornerS l) (x::y) = horner l x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [show hornerS (a::l) = constS (a,0) ++ mulS (varS 0) (hornerS l) from rfl,
      val_append,val_mul,ih]
    simp [rat]

theorem sat_root (k : RootCode) (x : ℝ) (y : List ℝ) :
    Sat (x::y) (rootD k) ↔
      x ∈ Set.Ioo (k.2.1 / ((k.2.2.2:ℝ)+1)) (k.2.2.1 / ((k.2.2.2:ℝ)+1)) ∧ horner k.1 x = 0 := by
  simp [rootD,val_horner,rat,and_assoc]

theorem sat_specifies (k : RootCode) (c : ℝ) :
    Sat [c] (specifiesD k) ↔ specifies k c := by
  simp only [specifiesD,uniqueD,sat_and,sat_ex,sat_not,sat_all,sat_imp,sat_eq,sat_root,
    val_horner,val_nil,val_var,List.getD_cons_zero,List.getD_cons_succ,
    specifies,ne_eq,and_assoc,and_imp]

