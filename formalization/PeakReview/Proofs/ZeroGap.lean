module

public import PeakReview.Proofs.ZeroRadius

/-! The relaxed loss is continuous along the opening path even if the orientation of the pair changes. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

namespace Zero

variable {v : Chart} {r x y : ℝ}

def magnitude (v : Chart) (i : Fin 2) := if i = 0 then |v.a| else v.b
def model (b : SwitchPair) (v : Chart) :=
  b.ν*(2+(2-|v.a|-v.b)*v.q - |v.a| * formula v (late b) (row b) 0 -
    v.b*formula v (late b) (row b) 1) +
    magnitude v (row b)*(v.diff*v.X+v.b*v.η+(2*b.ν-1)*|v.s|)

theorem relaxed (h : v.Bounds) (hk : 0 < v.k) (b : SwitchPair) :
    relaxedGap (v.key (late b) (row b)) v.data = model b v := by
  rw [relaxedGap,late_count,SectionData.α,(Chart.alpha h.u₀ _ _).1,Chart.beta hk,Chart.eta]
  change b.ν*(2+(2-|v.a|-v.b)*v.q - |v.a| * formula v (late b) (row b) 0 -
    v.b*formula v (late b) (row b) 1) +
    magnitude v (row b)*(v.diff*v.x/v.p+v.b*v.η+(2*b.ν-1)*|v.s|) = _
  rw [model,Chart.X,mul_div_assoc]

theorem p_bound (h : b.valid) (hz : b.Z (side b) = 0) : (chart b).p ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (h.1.1.trans (delayed h.1 hz))

theorem radius_at (h : b.valid) (hz : b.Z (side b) = 0) (i : Fin 2) :
    Tendsto (fun t => formula (tilt (chart b) t) (late b) (row b) i)
      (𝓝[>] (0:ℝ)) (𝓝 (b.R (col b i))) := by
  rw [←radius_form h hz]
  exact radius_limit (bounds h) (k_eq hz) (p_bound h hz) (caps h) _ _

theorem margin_at (h : b.valid) (hz : b.Z (side b) = 0) :
    Tendsto (fun t =>
      let v := tilt (chart b) t
      2+(2-|v.a|-v.b)*v.q - |v.a| * formula v (late b) (row b) 0 -
        v.b*formula v (late b) (row b) 1) (𝓝[>] (0:ℝ)) (𝓝 b.margin) := by
  have hk := k_eq hz
  have ha := limit hk Chart.a (by simp only [tilt];fun_prop)
  have hb := limit hk Chart.b (by simp only [tilt];fun_prop)
  have hq := limit hk Chart.q (by simp only [tilt];fun_prop)
  have ht := (tendsto_const_nhds (x := (2:ℝ))).add
    ((((tendsto_const_nhds (x := (2:ℝ))).sub ha.abs).sub hb).mul hq)
  rw [←margin b]
  exact (ht.sub (ha.abs.mul (radius_at h hz 0))).sub (hb.mul (radius_at h hz 1))

theorem loss_at (h : b.valid) (hz : b.Z (side b) = 0) :
    Tendsto (fun t =>
      let v := tilt (chart b) t
      v.diff*v.X+v.b*v.η) (𝓝[>] (0:ℝ)) (𝓝 (zeroLoss b)) := by
  have hk := k_eq hz
  have hd := limit hk Chart.diff (by simp only [Chart.diff,Chart.u,tilt];fun_prop)
  have hx := limit hk Chart.X (by simp only [Chart.X,tilt];fun_prop)
  have hb := limit hk Chart.b (by simp only [tilt];fun_prop)
  rw [←exact_loss h hz,shrink,←diff_zero hk]
  exact (hd.mul hx).add (hb.mul (eta_limit (bounds h) hk))

theorem gap_at (h : b.valid) (hz : b.Z (side b) = 0) :
    Tendsto (fun t => model b (tilt (chart b) t)) (𝓝[>] (0:ℝ)) (𝓝 (b.gap (zeroLoss b))) := by
  have hk := k_eq hz
  have ha := limit hk (fun v => magnitude v (row b)) (by
    simp only [magnitude,tilt];split <;> fun_prop)
  have hs := limit hk Chart.s (by simp only [Chart.s,tilt];fun_prop)
  rw [SwitchPair.gap,←alpha_row,←abs_s h]
  exact ((margin_at h hz).const_mul b.ν).add
    (ha.mul ((loss_at h hz).add (hs.abs.const_mul (2*b.ν-1))))

