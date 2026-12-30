module

public import PeakReview.Proofs.DualBasis

/-! Scaled interval endpoints and their products. The Boolean sign records which endpoint is used, including for mixed lower and upper factors. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Dual


abbrev Box := ℕ → ℕ
def scale : ℕ := 32768
def up (e : ℕ) : Bool := Nat.beq (Nat.mod e 2) 1
def idx (e : ℕ) : ℕ := Nat.div e 2

def delta (p : Point) (b : Box) (e : ℕ) := (scale:ℝ) * p (idx e) - b e
def Inside (p : Point) (b : Box) : Prop :=
  ∀ e, e < 64 → 0 ≤ if up e then -(delta p b e) else delta p b e

def update (b : Box) (e z : ℕ) : Box := fun i =>
  bif Nat.beq i e then z else b i

def setLo (b : Box) (i z : ℕ) := update b (Nat.mul i 2) z
def setHi (b : Box) (i z : ℕ) := update b (Nat.succ (Nat.mul i 2)) z

variable {p : Point} {b : Box} {i j e z : ℕ}

theorem Inside.lo (h : Inside p b) (h₀ : (z:ℝ) ≤ scale * p i) :
    Inside p (setLo b i z) := by
  intro e he
  by_cases h' : e = i*2
  · subst e
    have hs : setLo b i z (i*2) = z := by simp [setLo,update]
    simp only [delta,hs]
    have he₁ : up (i*2) = false := by
      change Nat.beq ((i*2)%2) 1 = false
      rw [Nat.mul_mod_left]
      rfl
    have he₂ : idx (i*2) = i := Nat.mul_div_cancel i (by decide)
    rw [he₁,he₂,ite_eq_right Bool.false_ne_true]
    exact sub_nonneg.mpr h₀
  have hs : setLo b i z e = b e := by
    unfold setLo update
    rw [Bool.cond_eq_ite]
    exact ite_eq_right (fun h => h' (Nat.beq_eq.mp h))
  simpa only [delta,hs] using h e he

theorem Inside.hi (h : Inside p b) (h₀ : (scale:ℝ) * p i ≤ z) :
    Inside p (setHi b i z) := by
  intro e he
  by_cases h' : e = i*2+1
  · subst e
    have hs : setHi b i z (i*2+1) = z := by simp [setHi,update]
    simp only [delta,hs]
    have he₁ : up (i*2+1) = true := Nat.beq_eq.mpr (by change (i*2+1)%2=1;omega)
    have he₂ : idx (i*2+1) = i := by change (i*2+1)/2=i;omega
    rw [he₁,he₂,ite_eq_left rfl]
    exact neg_nonneg.mpr (sub_nonpos.mpr h₀)
  have hs : setHi b i z e = b e := by
    unfold setHi update
    rw [Bool.cond_eq_ite]
    exact ite_eq_right (fun h => h' (Nat.beq_eq.mp h))
  simpa only [delta,hs] using h e he

theorem Inside.split (h : Inside p b) (i z : ℕ) :
    Inside p (setHi b i z) ∨ Inside p (setLo b i z) := by
  rcases le_total ((scale:ℝ) * p i) (z:ℝ) with h₀|h₀
  · exact .inl (h.hi h₀)
  exact .inr (h.lo h₀)

def orientRow (neg : Bool) (x : Row) : Row := bif neg then x.flip else x

def bound (b : Box) (e : ℕ) : Row :=
  orientRow (up e) (((Row.atom (idx e)).times scale).plus ((Row.atom 0).times (b e)).flip)

def corner (b : Box) (i j : ℕ) : Row :=
  let d := (Row.atom (pair (idx i) (idx j))).times (Nat.mul scale scale)
  let a := (Row.atom (idx i)).times (Nat.mul scale (b j))
  let c := (Row.atom (idx j)).times (Nat.mul scale (b i))
  let e := (Row.atom 0).times (Nat.mul (b i) (b j))
  orientRow (Bool.xor (up i) (up j)) ((d.plus e).plus (a.plus c).flip)

theorem index_lt (h : i < 64) : idx i < 32 := by change i/2 < 32;omega

theorem bound_valid (hp : Proper p) (hb : Inside p b) (he : e < 64) : Good p (bound b e) := by
  have hv : Means p (Row.atom 0) 1 := hp.one ▸ single p (i := 0) (by decide)
  have hx := ((single p (index_lt he)).times scale).plus (hv.times (b e)).flip
  rw [mul_one,←sub_eq_add_neg] at hx
  have hl := hb e he
  unfold bound orientRow
  cases hu : up e <;> rw [hu] at hl
  · exact ⟨_,hx,hl⟩
  exact ⟨_,hx.flip,hl⟩

theorem corner_valid (hp : Proper p) (hb : Inside p b) (hi : i < 64) (hj : j < 64) :
    Good p (corner b i j) := by
  have hv : Means p (Row.atom 0) 1 := hp.one ▸ single p (i := 0) (by decide)
  have h₁ := (pair_den p (index_lt hi) (index_lt hj)).times (scale*scale)
  have h₂ := (single p (index_lt hi)).times (scale*b j)
  have h₃ := (single p (index_lt hj)).times (scale*b i)
  have h₄ := hv.times (b i*b j)
  have hr := (h₁.plus h₄).plus (h₂.plus h₃).flip
  have he : (((scale*scale:ℕ):ℝ) * (p (idx i)*p (idx j)) + ((b i*b j:ℕ):ℝ)*1) +
      -(((scale*b j:ℕ):ℝ)*p (idx i) + ((scale*b i:ℕ):ℝ)*p (idx j)) =
      delta p b i * delta p b j := by unfold delta;push_cast;ring
  rw [he] at hr
  have hn := mul_nonneg (hb i hi) (hb j hj)
  unfold corner orientRow
  cases hu : up i <;> cases hw : up j <;> simp [hu,hw] at hn
  · exact ⟨_,hr,hn⟩
  · exact ⟨_,hr.flip,neg_nonneg.mpr hn⟩
  · exact ⟨_,hr.flip,neg_nonneg.mpr hn⟩
  exact ⟨_,hr,hn⟩

