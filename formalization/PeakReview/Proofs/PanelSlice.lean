module

public import PeakReview.Proofs.BaseGrid

/-! Two signs of each measured row on either terminal evaluation vector. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

namespace E7

local notation "N₀" => tScale
variable {J I : ZI} {i : Fin 32} {j : Fin 2} {p : Bool}

namespace Panel.Valid
variable {U : Panel} (h : U.Valid H x)
include h

theorem source : Source false N₀ U.L U.w.z U.det x H.z :=
  ⟨tpos,h.hx,h.base.hz,by simpa only [Bool.false_eq_true,↓reduceIte,mul_one] using h.ht,
    fun _ => h.box⟩

theorem tight (hd : U.w.d ≠ 2) :
    (sliced H.z |H.v 0| (1-H.a) (1-H.b) (1-H.g)).Nonempty := by
  have he := h.base.realData.single_tight hd
  rcases le_total 0 (H.v 0) with hv|hv
  · rw [abs_of_nonneg hv];exact ⟨_,he⟩
  rw [abs_of_nonpos hv];exact ⟨_,Slab.opposite he⟩

theorem radii (hd : U.w.d ≠ 2) :
    (N₀:ℝ)*measuredRad x H.z |H.v 0| ≤ U.vals.r ∧
    (N₀:ℝ)*measuredRad x H.z |H.v 1| ≤ U.vals.s := by
  have ht := h.base.realData
  have hh : (sliced H.z |H.v 1| 1 1 1).Nonempty := by
    apply exists_row zero_le_one zero_le_one zero_le_one (abs_nonneg _)
    simpa only [oneNorm,one_mul,add_assoc] using ht.v1
  exact ⟨h.source.radius h.base.hv.2.1.2 (full_of ht.a ht.b (abs_nonneg _) (h.tight hd)),
    h.source.radius h.base.hv.2.2.2 hh⟩

theorem paired (hd : U.w.d ≠ 2) :
    0 ≤ U.vals.pairSum ∧
    (N₀:ℝ)*halfBound x H.z |H.v 0| H.a H.b H.g ≤ U.vals.half ∧
    (N₀:ℝ)*biasBound x H.z |H.v 0| H.a H.b H.g ≤ U.vals.bias := by
  have ht := h.base.realData
  exact h.source.half_bias h.base.hv.2.1.2 ⟨ht.a,ht.a1⟩ ⟨ht.b,ht.b1⟩
    ⟨abs_nonneg _,ht.g1⟩ h.base.ha.2.1 h.base.hb.2.1 h.base.hg.2
    h.base.ha.1 h.base.hb.1 (h.tight hd) U.w.v.y

theorem guard_pair : U.w.d = 2 ∨ 0 ≤ U.vals.pairSum :=
  or_iff_not_imp_left.mpr (fun hd => (h.paired hd).1)

end Panel.Valid

theorem one_limit (z : Point) : oneNorm z ≤ 2*‖z‖ := by
  unfold oneNorm;linarith only [abs_coord z 0,abs_coord z 1]

theorem box_limits (ht : termDomain D H) : oneNorm H.v ≤ 50 ∧ oneNorm H.x ≤ 50 := by
  have h := data ht
  have hz : ‖H.z‖ ≤ 3 := by
    have he := (term_box ht).2.1
    have hu : termK D ≤ 3*N₀ := by
      unfold termK
      split_ifs <;> decide
    have hb := he.trans (Int.cast_le.mpr hu)
    rw [Int.cast_mul,Int.cast_ofNat,mul_comm (3:ℝ)] at hb
    exact le_of_mul_le_mul_left hb (num tpos)
  have hv := cut_norm h.start h.active h.first
  have hx := cut_norm h.active h.next h.second
  constructor <;> linarith only [one_limit H.x,one_limit H.v,one_limit H.z,hx,hv,hz,h.qrange.2]

