module

public import PeakReview.Proofs.Header

/-! Affine interpolation on the signed projection segments includes zero and a repeated q endpoint. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

variable {z : SecKey} {w : SectionData} {i j : Fin 2} {g p q x y : ℝ}

variable {m : Multiplier} {s : Simplex 5} {root : SectionRoot} {v : Vec 5}
  {a b : Polarized} {t r : ℝ} {d ss : ℤ} {Q : Poly5}

theorem segment {a b u : ℝ} (h : a ≤ u) (h' : u ≤ b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, interp t a b = u := by
  rcases (h.trans h').eq_or_lt with he|hl
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [interp,le_antisymm h (h'.trans he.ge)]⟩
  have hp := sub_pos.mpr hl
  exact ⟨(u-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr h) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right h' a)⟩,by unfold interp;field_simp;ring⟩

theorem blend {a b : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ interp t a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)

theorem same (x t : ℝ) : interp t x x = x := by unfold interp;ring

theorem score_interp (m : Multiplier) (v : Vec 5) (a : Polarized) (t q q' r r' g g' : ℝ) :
    score m v (interp t q q') (interp t r r') (interp t g g') a =
      interp t (score m v q r g a) (score m v q' r' g' a) := by
  simp only [score,cost,side]
  split
  · simp only [linear,interp];ring
  cases (a.extra[m.column-2]?) <;>
    simp only [Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,linear,interp] <;> ring

theorem zero_proj (z : SecKey) : (0:ℤ) ∈ z.projections := by
  unfold SecKey.projections
  split_ifs <;> simp

theorem projection (hw : coveredSection z root w) :
    ∃ ss ∈ z.projections, (ss:ℝ)*|w.s| = w.s ∧ |(ss:ℝ)| * |w.s| = |w.s| := by
  obtain ⟨_,_,_,_,_,hp,hn,_⟩ := hw
  rcases lt_trichotomy 0 w.s with h|h|h
  · exact ⟨1,hp h,by simp [abs_of_pos h],by simp⟩
  · exact ⟨0,zero_proj z,by simp [←h],by simp [←h]⟩
  exact ⟨-1,hn h,by simp [abs_of_neg h],by simp⟩

theorem input_value (hv : ∀ i, w.base i = ∑ j, v j*(s j i:ℝ)) (i : Fin 5) :
    (inputs s i).value v = w.base i := (Sparse.input ..).trans (hv i).symm

theorem Accepted.at_probe (h : Accepted z root s m) (d : Data z w)
    (hw : coveredSection z root w) (hn : ∀ i, 0 ≤ v i)
    (hv : ∀ i, w.base i = ∑ j, v j*(s j i:ℝ))
    (ha : a ∈ triple z root s m.alternate j) (hs : ss ∈ z.projections) :
    useCol m a.extra.length ∧ 0 ≤ score m v w.q (ss*w.q) (|(ss:ℝ)| * w.q) a := by
  obtain ⟨_,_,hd,_,hl,_⟩ := hw
  have hd' : (0:ℝ) < root.lower.2 := by exact_mod_cast hd
  let l := (root.lower.1:ℝ)*w.p/root.lower.2
  have hq : l ≤ w.q := (div_le_iff₀ hd').mpr (by rwa [mul_comm w.q])
  obtain ⟨ht,h₁⟩ := h.endpoint hn ha hs (Q := SP.byInt root.lower.1 (inputs s 0))
    (by simp [headers]) (q := l) (by
      rw [Sparse.byInt,input_value hv,mul_div_cancel₀ _ hd'.ne'];rfl) hd
  have h₂ := (h.endpoint hn ha hs (Q := inputs s 4) (d := 2) (by simp [headers])
    (q := 1/2) (by rw [input_value hv];simp [SectionData.base]) (by decide)).2
  obtain ⟨t,ht',he⟩ := segment hq d.q
  have hh := blend ht' h₁ h₂
  rw [←score_interp,show interp t (↑ss*l) (↑ss*(1/2)) = (ss:ℝ)*interp t l (1/2) by
    unfold interp;ring,show interp t (|(ss:ℝ)| * l) (|(ss:ℝ)| * (1/2)) =
    |(ss:ℝ)| * interp t l (1/2) by unfold interp;ring,he] at hh
  exact ⟨ht,hh⟩

theorem Accepted.at_projection (h : Accepted z root s m) (d : Data z w)
    (hw : coveredSection z root w) (hn : ∀ i, 0 ≤ v i)
    (hv : ∀ i, w.base i = ∑ j, v j*(s j i:ℝ))
    (ha : a ∈ triple z root s m.alternate j) :
    useCol m a.extra.length ∧ 0 ≤ score m v w.q w.s |w.s| a := by
  obtain ⟨ht,h₀⟩ := h.at_probe d hw hn hv ha (zero_proj z)
  simp only [Int.cast_zero,abs_zero,zero_mul] at h₀
  obtain ⟨ss,hs,he,he'⟩ := projection hw
  obtain ⟨t,ht',hv'⟩ := segment (abs_nonneg w.s) d.s
  have hh := blend ht' h₀ (h.at_probe d hw hn hv ha hs).2
  have mul (a : ℝ) : interp t 0 (a*w.q) = a*|w.s| := by
    rw [←hv'];unfold interp;ring
  rw [←score_interp,same,mul,mul,he,he'] at hh
  exact ⟨ht,hh⟩

