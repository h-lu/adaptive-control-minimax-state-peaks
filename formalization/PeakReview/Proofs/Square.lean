module

public import PeakReview.Proofs.FourSection

/-! Response intervals and the simultaneous square retained on each of three rows. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

variable {S : Set (Vec 4)} {X Y Q : Vec 4} {K J : ℝ}

def contains (S : Set (Vec 4)) (X Y : Vec 4) :=
  ∀ b c : ℝ, |b| ≤ 1 → |c| ≤ 1 → b • X + c • Y ∈ S

def plate (s Q X Y : Vec 4) :=
  ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → b • X + c • Y + a • Q ∈ flat s

theorem contains.flip (h : contains S X Y) : contains S Y X :=
  fun b c hb hc => by rw [add_comm];exact h _ _ hc hb

theorem contains.gain (h : contains S X Y) (z : Vec 4) :
    ∃ p ∈ S, p ⬝ᵥ z = |X ⬝ᵥ z| + |Y ⬝ᵥ z| :=
  ⟨_,h _ _ (outward_abs (X ⬝ᵥ z)).le (outward_abs (Y ⬝ᵥ z)).le,
    by rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
      outward_mul,outward_mul]⟩

theorem contains.kill (h : contains S X Y) (hX : X ⬝ᵥ v ≠ 0) (hY : |Y ⬝ᵥ v| ≤ |X ⬝ᵥ v|) :
    Y - ((Y ⬝ᵥ v)/(X ⬝ᵥ v)) • X ∈ S ∧ (Y - ((Y ⬝ᵥ v)/(X ⬝ᵥ v)) • X) ⬝ᵥ v = 0 := by
  constructor
  · have h0 := h (-((Y ⬝ᵥ v)/(X ⬝ᵥ v))) 1
      (by rw [abs_neg,abs_div,div_le_one (abs_pos.mpr hX)];exact hY) abs_one.le
    rwa [neg_smul,one_smul,add_comm,←sub_eq_add_neg] at h0
  exact subtract_dot hX Y

theorem plate.gain (h : plate s Q X Y) (z : Vec 4) :
    ∃ p ∈ flat s, p ⬝ᵥ z = |Q ⬝ᵥ z| + (|X ⬝ᵥ z|+|Y ⬝ᵥ z|) := by
  refine ⟨_,h _ _ _ (outward_abs (Q ⬝ᵥ z)).le
    (outward_abs (X ⬝ᵥ z)).le (outward_abs (Y ⬝ᵥ z)).le,?_⟩
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,outward_mul]
  rw [add_comm]

theorem plate.square (h : plate s Q X Y) (hK : |Q ⬝ᵥ z| = K) (hJ : |X ⬝ᵥ z|+|Y ⬝ᵥ z| = J)
    (hjk : J < K) (hr : 0 ≤ r) (ha : |a| ≤ K-J+r) :
    contains (halfDiff (band (flat s) z r a)) (subtract z Q X) (subtract z Q Y) := by
  have hk : Q ⬝ᵥ z ≠ 0 := abs_pos.mp (by rw [hK];linarith [abs_nonneg (X ⬝ᵥ z),abs_nonneg (Y ⬝ᵥ z)])
  intro b c hb hc
  have hle : |(b • X+c • Y) ⬝ᵥ z| ≤ J := by
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,←hJ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hb)
      (mul_le_of_le_one_left (abs_nonneg _) hc)
  rw [←subtract_lin]
  refine retained_subtract hk hr ?_ (hle.trans (hjk.le.trans_eq hK.symm)) (by linarith)
  intro t ht
  refine ⟨h _ _ _ ht hb hc,?_⟩
  rw [neg_add,←neg_smul,←neg_smul]
  exact h _ _ _ ht (by rwa [abs_neg]) (by rwa [abs_neg])

structure Supply (s z X Y : Vec 4) (r A C : ℝ) : Prop where
  take : ∀ w : ℝ, |w| ≤ A → (band (flat s) z r w).Nonempty
  keep : ∀ w : ℝ, |w| ≤ C → contains (halfDiff (band (flat s) z r w)) X Y

theorem Supply.flip (h : Supply s z X Y r a b) : Supply s z Y X r a b :=
  ⟨h.take,fun w hw => (h.keep w hw).flip⟩

theorem plate.supply (h : plate s Q X Y) (hK : |Q ⬝ᵥ z| = K) (hJ : |X ⬝ᵥ z|+|Y ⬝ᵥ z| = J)
    (hjk : J < K) (hr : 0 ≤ r) :
    Supply s z (subtract z Q X) (subtract z Q Y) r (K+J+r) (K-J+r) := by
  refine ⟨?_,fun _ => h.square hK hJ hjk hr⟩
  intro w hw
  obtain ⟨p,hp,he⟩ := h.gain z
  rw [hK,hJ] at he
  have hJ' : 0 ≤ J := hJ ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hpos : 0 < p ⬝ᵥ z := by linarith
  exact answer (p := p) (fun _ => flat_scale hp) hpos.ne' hr
    (by rwa [abs_of_pos hpos,he])

