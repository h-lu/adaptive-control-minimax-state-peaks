module

public import PeakReview.Proofs.PickValues

/-! Read the two exact radii and both allowed loss bounds back at the physical switch. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

variable {g : ZoneFamily}

def key (b : SwitchPair) (g : ZoneFamily) := (chart b).key g (row b)

theorem rad_eq (h : b.valid) (hk : 0 < (chart b).k) (g : ZoneFamily) (i : Fin 2) :
    sectionRadius (key b g) (chart b).data i = b.R (col b i) := by
  have hn := nonempty h (col b i)
  have hr := (measure h (col b i)).2
  rw [interval_eq hk] at hn hr
  exact (Chart.radius_eq (bounds h) hk hn ((response h i).trans (resp_abs h _).symm)
    g (row b)).trans hr

theorem loss_le (h : b.valid) (hk : 0 < (chart b).k) (g : ZoneFamily) (alt : Bool)
    (ha : alt = true → (key b g).allowAlt = true) :
    sectionLoss (key b g) (chart b).data alt ≤ b.distance := by
  have he := response h (row b)
  rw [at_row,←resp_abs h] at he
  have hn := nonempty h b.i
  rw [interval_eq hk] at hn
  rw [←distance h,interval_eq hk]
  exact Chart.lower (bounds h) hk hn (small_image h hk) he g alt ha

theorem margin (b : SwitchPair) :
    2+(2-|(chart b).a|-(chart b).b)*(chart b).q -
      |(chart b).a| * b.R (main b) - (chart b).b*b.R (side b) = b.margin := by
  rw [abs_a,SwitchPair.margin,Gain.sum_abs b.d (main b)]
  change 2+(2-|b.d (main b)| - |b.d (side b)|)*(1/b.D)-|b.d (main b)| * b.R (main b) -
    |b.d (side b)| * b.R (side b) = _
  unfold side
  generalize main b = j
  fin_cases j
  · change 2+(2-|b.d 0| - |b.d 1|)*(1/b.D)-|b.d 0| * b.R 0 - |b.d 1| * b.R 1 =
      2+(2-(|b.d 0|+|b.d 1|))/b.D-|b.d 0| * b.R 0-|b.d 1| * b.R 1
    ring
  change 2+(2-|b.d 1| - |b.d 0|)*(1/b.D)-|b.d 1| * b.R 1 - |b.d 0| * b.R 0 =
    2+(2-(|b.d 1|+|b.d 0|))/b.D-|b.d 0| * b.R 0-|b.d 1| * b.R 1
  ring

theorem alpha_row (b : SwitchPair) :
    (if row b = 0 then |(chart b).a| else (chart b).b) = |b.d b.i| := by
  rw [abs_a,←at_row b]
  unfold col
  split <;> rfl

theorem gap_eq (h : b.valid) (hk : 0 < (chart b).k) (hg : ((key b g).ν : ℝ) = b.ν)
    (alt : Bool) :
    sectionGap (key b g) (chart b).data alt = b.gap (sectionLoss (key b g) (chart b).data alt) := by
  have ha : (chart b).data.a (key b g) = |(chart b).a| :=
    (Chart.alpha (bounds h).u₀ g (row b)).1
  have hi : (chart b).data.α (key b g) = |b.d b.i| := by
    rw [SectionData.α,ha,Chart.beta hk];exact alpha_row b
  rw [sectionGap,hg,hi,ha,Chart.beta hk,rad_eq h hk,rad_eq h hk,SwitchPair.gap,
    show (chart b).data.s = (chart b).s from rfl,abs_s h]
  exact congrArg (fun x => b.ν * x + |b.d b.i| *
    (sectionLoss (key b g) (chart b).data alt + (2*b.ν-1)*|b.d ⬝ᵥ b.V|)) (margin b)

