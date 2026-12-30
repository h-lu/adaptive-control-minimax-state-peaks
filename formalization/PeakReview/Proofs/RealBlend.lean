module

public import PeakReview.Proofs.Separate

/-! The two cross terms are added before testing. Their common weight is t(1−t). -/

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

variable {X Y X' Y' : Value} {x' : ℝ} {alt : Bool}

theorem in_x (z : SecKey) (w : SectionData) (m : Multiplier) (X Y : Value) (x x' t : ℝ) :
    expression z w m X Y (interp t x x') =
      interp t (expression z w m X Y x) (expression z w m X Y x') := by
  simpa only [mix_same] using
    expression_mix z w m t (show changes X Y x X Y x' from .inr (.inr ⟨rfl,rfl⟩))

theorem quadratic (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h₀ : 0 ≤ expression z w m X Y X.x) (h₁ : 0 ≤ expression z w m X' Y X'.x)
    (hm : 0 ≤ expression z w m X Y X'.x + expression z w m X' Y X.x) :
    0 ≤ expression z w m (mix t X X') Y (mix t X X').x := by
  have hh := expression_mix z w m t
    (show changes X Y (interp t X.x X'.x) X' Y (interp t X.x X'.x) from .inl ⟨rfl,rfl⟩)
  rw [mix_same,same,in_x z w m X Y,in_x z w m X' Y] at hh
  rw [show (mix t X X').x = interp t X.x X'.x from rfl,hh]
  unfold interp
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) hm
  linarith only [h,mul_nonneg (sq_nonneg (1-t)) h₀,mul_nonneg (sq_nonneg t) h₁]

theorem block_eval (hv : ∀ i, w.base i = ∑ j, v j*(s j i:ℝ))
    (z : SecKey) (root : SectionRoot) (m : Multiplier) (j i k : Fin 2) :
    score m v w.q w.s |w.s| (block z root s m.alternate j i k) =
    expression z w m (read w (root.xx i)) (read w (root.yy j)) (read w (root.xx k)).x := by
  rw [block,read_score hv,read_endpoint hv,read_endpoint hv]
  exact congrArg (expression z w m _ _) (congrArg Value.x (read_endpoint hv (root.xx k)))

theorem block_length (hv : ∀ i, w.base i = ∑ j, v j*(s j i:ℝ))
    (z : SecKey) (root : SectionRoot) (alt : Bool) (j i k : Fin 2) :
    (block z root s alt j i k).extra.length = (extras z w).length := by
  rw [block,←List.length_map (f := linear v w.q w.s),read_extra hv,extra_length]

theorem Accepted.at_y (h : Accepted z root s m) (d : Data z w)
    (hw : coveredSection z root w) (hn : ∀ i, 0 ≤ v i)
    (hv : ∀ i, w.base i = ∑ j, v j*(s j i:ℝ)) (j : Fin 2) :
    useCol m (extras z w).length ∧
      0 ≤ expression z w m (actual z w 0) (read w (root.yy j)) w.x := by
  let f := block z root s m.alternate j
  have hh := fun a (ha : a ∈ triple z root s m.alternate j) => h.at_projection d hw hn hv ha
  obtain ⟨hc,h₀⟩ := hh (f 0 0) (by simp [triple,f])
  have h₁ := (hh (f 1 1) (by simp [triple,f])).2
  have h₂ := (hh ((f 0 1).plus (f 1 0)) (by simp [triple,f])).2
  unfold f at hc h₀ h₁ h₂
  rw [block_length hv] at hc
  rw [block_eval hv] at h₀ h₁
  rw [score_add _ _ _ _ _ (by rw [block_length hv,block_length hv]),block_eval hv,block_eval hv] at h₂
  obtain ⟨t,ht,he⟩ := interpolate_row hw.2.2.2.2.2.2.2.1
  have hq := quadratic ht h₀ h₁ h₂
  rw [he] at hq
  exact ⟨hc,hq⟩

theorem Accepted.at_actual (h : Accepted z root s m) (d : Data z w)
    (hw : coveredSection z root w) (hr : represents s w.base) :
    useCol m (extras z w).length ∧
      0 ≤ expression z w m (actual z w 0) (actual z w 1) w.x := by
  obtain ⟨v,hn,hv⟩ := hr
  obtain ⟨hc,h₀⟩ := h.at_y d hw hn hv 0
  obtain ⟨_,h₁⟩ := h.at_y d hw hn hv 1
  obtain ⟨t,ht,he⟩ := interpolate_row hw.2.2.2.2.2.2.2.2
  have hh := blend ht h₀ h₁
  rw [←expression_mix _ _ _ _ (Or.inr (Or.inl ⟨rfl,rfl⟩)),mix_same,same,he] at hh
  exact ⟨hc,hh⟩

