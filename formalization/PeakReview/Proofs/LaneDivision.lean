module

public import PeakReview.Proofs.LaneQuot

/-! A quotient up to 63 bits with a short path when every quotient fits in the low half. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp

variable {x y z a b k j : ℕ} {f g h : ℕ → ℕ}


def L := (4294967296 : ℕ)
def H := (2147483648 : ℕ)

theorem low : L = 2^32 := by decide
theorem high : H = 2^31 := by decide
theorem th : T = H*L := by decide

def divide (n x y : ℕ) : ℕ :=
  let v := shr n x 32
  bif Nat.beq (geq n v y) 0 then (quot n x 32 y).1
  else
    let ⟨p,r⟩ := quot n v 31 y
    let w := Nat.land x (lowMask n 32) +ₗ (r *ₗ L)
    (p *ₗ L) +ₗ (quot n w 32 y).1

theorem quotient_split (a b : ℕ) (hb : 0 < b) :
    a/L/b*L+(a%L + (a/L%b)*L)/b = a/b := by
  have he : a%L+(a/L%b)*L+(a/L/b*L)*b = a := by
    rw [mul_right_comm (a/L/b),add_assoc,←add_mul,Nat.mod_add_div' ..]
    exact Nat.mod_add_div' .. 
  calc
    _ = (a%L+(a/L%b)*L+(a/L/b*L)*b)/b := by rw [Nat.add_mul_div_right _ _ hb,add_comm]
    _ = _ := by rw [he]

theorem Data.half (hx : Data n x f) (hf : ∀ j, j < n → f j < T) :
    Data n (Lanes.shr n x 32) (fun j => f j / L) ∧ ∀ j, j < n → f j / L < H := by
  refine ⟨hx.shr (by decide : 32 ≤ 64),?_⟩
  intro j hj
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < L)).mpr ((hf _ hj).trans_eq th)

theorem Data.longQuot (hx : Data n x f) (hy : Data n y g)
    (hf : ∀ j, j < n → f j < T) (hg : ∀ j, j < n → 0 < g j ∧ g j < H) :
    Data n (Lanes.divide n x y) (fun j => f j/g j) := by
  obtain ⟨hv,hl⟩ := hx.half hf
  have hgt : ∀ j, j < n → g j * 2^32 ≤ T := by
    intro j hj;rw [←low,th];exact Nat.mul_le_mul_right _ (hg j hj).2.le
  simp only [Lanes.divide,Bool.cond_eq_ite,Nat.beq_eq]
  split
  next he =>
    have hh := hv.geq_val hy (fun j hj => (hl j hj).trans (by decide))
      (fun j hj => (hg j hj).2.trans (by decide))
    apply (hx.divide hy _).1
    intro j hj
    have h := hh.off he hj
    simp only [decide_eq_false_iff_not,not_le] at h
    exact ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < L)).mp h,hgt j hj⟩
  obtain ⟨hp,hr⟩ := hv.divide hy (k := 31) (by
    intro j hj;rw [←high]
    have ht : g j * H ≤ H * H := Nat.mul_le_mul_right _ (hg j hj).2.le
    exact ⟨(hl j hj).trans_le (Nat.le_mul_of_pos_left _ (hg j hj).1),ht.trans (by decide)⟩)
  have hm : ∀ j, j < n → f j%L+(f j/L%g j)*L < g j * L := by
    intro j hj
    have ht := Nat.mul_le_mul_right L (show f j/L%g j+1 ≤ g j from Nat.mod_lt _ (hg j hj).1)
    rw [add_mul,one_mul] at ht
    have := Nat.mod_lt (f j) (by decide : 0 < L)
    omega
  have hu : ∀ j, j < n → f j%L+(f j/L%g j)*L < B :=
    fun i hi => (hm _ hi).trans_le ((hgt i hi).trans (by decide))
  have hd := hx.land (mask n (by decide : 32 ≤ 64))
  have hv' := hd.change (g := fun j => f j%L) (fun i hi => by rw [Nat.and_two_pow_sub_one_eq_mod,low])
  have ha := hr.mul L fun i hi => (Nat.le_add_left ..).trans_lt (hu i hi)
  have hw := hv'.add ha hu
  have hq := (hw.divide hy (k := 32) fun i hi => ⟨hm _ hi,hgt _ hi⟩).1
  have he : ∀ j, j < n → f j/L/g j*L + (f j%L+(f j/L%g j)*L)/g j < B :=
    fun i hi => (quotient_split _ _ (hg i hi).1).trans_lt ((Nat.div_le_self ..).trans_lt (hx.fits _ hi))
  have ht := hp.mul L fun i hi => (Nat.le_add_right ..).trans_lt (he i hi)
  exact (ht.add hq he).change fun i hi => quotient_split _ _ (hg i hi).1

