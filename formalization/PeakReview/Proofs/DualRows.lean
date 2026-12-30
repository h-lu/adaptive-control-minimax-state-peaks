module

public import PeakReview.Proofs.DualDigits

/-! A packed linear combination of valid inequalities. Each digit position has an arbitrary nonnegative real interpretation. The checked contradiction includes a strict positive constant. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Dual


/-- Positive and negative contributions may be accumulated independently. -/
structure Row where
  pos : ℕ
  neg : ℕ
  mass : ℕ
  deriving Repr

namespace Row

def blank : Row := ⟨0,0,0⟩
def atom (i : ℕ) : Row := ⟨Nat.shiftLeft 1 (Nat.mul (width+1) i),0,1⟩
def flip (x : Row) : Row := ⟨x.neg,x.pos,x.mass⟩
def plus (x y : Row) : Row :=
  ⟨Nat.add x.pos y.pos,Nat.add x.neg y.neg,Nat.add x.mass y.mass⟩
def times (c : ℕ) (x : Row) : Row :=
  ⟨Nat.mul c x.pos,Nat.mul c x.neg,Nat.mul c x.mass⟩

def positive (n : ℕ) (x : Row) : Bool :=
  Nat.blt x.mass (2^width) && Nat.ble x.neg x.pos &&
    flagsOK n (Nat.sub x.pos x.neg)

def value (v : Fin n → ℝ) (p : Fin n → ℤ) : ℝ := ∑ i, (p i:ℝ)*v i

/-- A witness connects a packed integer and the real linear functional. -/
def denotes (v : Fin n → ℝ) (x : Row) (t : ℝ) : Prop :=
  ∃ p : Fin n → ℤ, reprZ p = (x.pos:ℤ) - x.neg ∧ total p ≤ x.mass ∧ value v p = t

def valid (v : Fin n → ℝ) (x : Row) : Prop := ∃ t, denotes v x t ∧ 0 ≤ t

variable {v : Fin n → ℝ} {x y : Row} {t u : ℝ}

theorem blank_den (v : Fin n → ℝ) : denotes v blank 0 :=
  ⟨fun _ => 0,by simp [reprZ,blank],by simp [total],by simp [value]⟩

theorem blank_ok (v : Fin n → ℝ) : valid v blank := ⟨_,blank_den _,le_rfl⟩

theorem at_pos (v : Fin n → ℝ) (j : Fin n) : denotes v (atom j.val) (v j) := by
  refine ⟨fun i => if i = j then 1 else 0,?_,?_,?_⟩
  · simp [reprZ,atom,Nat.shiftLeft_eq,radix,pow_mul,ite_mul]
  · simp [total,atom,apply_ite Int.natAbs]
  · simp [value,ite_mul]

theorem denotes.flip (h : denotes v x t) : denotes v x.flip (-t) := by
  obtain ⟨p,hp,hm,rfl⟩ := h
  refine ⟨fun i => -p i,?_,?_,?_⟩
  · simp only [reprZ,neg_mul,Finset.sum_neg_distrib,Row.flip] at *
    rw [hp,neg_sub]
  · simpa only [total,Int.natAbs_neg,Row.flip] using hm
  · simp [value]

theorem denotes.plus (h : denotes v x t) (g : denotes v y u) :
    denotes v (x.plus y) (t+u) := by
  obtain ⟨p,hp,hm,rfl⟩ := h
  obtain ⟨q,hq,hn,rfl⟩ := g
  refine ⟨fun i => p i + q i,?_,?_,?_⟩
  · simp only [reprZ,add_mul,Finset.sum_add_distrib] at hp hq ⊢
    rw [hp,hq]
    change _ = ((x.pos + y.pos:ℕ):ℤ) - ((x.neg + y.neg:ℕ):ℤ)
    push_cast;ring
  · apply le_trans (Finset.sum_le_sum (fun i _ => Int.natAbs_add_le (p i) (q i)))
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add hm hn
  · simp [value,add_mul,Finset.sum_add_distrib]

theorem denotes.times (h : denotes v x t) (k : ℕ) : denotes v (times k x) (k*t) := by
  obtain ⟨p,hp,hm,rfl⟩ := h
  refine ⟨fun i => (k:ℤ)*p i,?_,?_,?_⟩
  · simp only [reprZ,mul_assoc,←Finset.mul_sum] at hp ⊢
    rw [hp]
    change _ = ((k*x.pos:ℕ):ℤ) - ((k*x.neg:ℕ):ℤ)
    push_cast;ring
  · simp only [total,Int.natAbs_mul,Int.natAbs_natCast,←Finset.mul_sum]
    exact Nat.mul_le_mul_left k hm
  · simp [value,mul_assoc,Finset.mul_sum]

theorem valid.plus (h : valid v x) (g : valid v y) : valid v (x.plus y) := by
  obtain ⟨_,hx,h⟩ := h
  obtain ⟨_,hy,g⟩ := g
  exact ⟨_,hx.plus hy,add_nonneg h g⟩

theorem valid.times (h : valid v x) (k : ℕ) : valid v (times k x) := by
  obtain ⟨_,hx,h⟩ := h
  exact ⟨_,hx.times k,mul_nonneg (Nat.cast_nonneg _) h⟩

theorem denotes.nonneg (h : denotes v x t) (hv : ∀ i, 0 ≤ v i)
    (he : positive n x) : 0 ≤ t := by
  obtain ⟨p,hp,hm,rfl⟩ := h
  simp only [positive,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at he
  obtain ⟨⟨ha,hb⟩,hc⟩ := he
  have hd : 2*total p < radix := by
    unfold radix
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hm ha) (by decide)
  have hh : 0 ≤ reprZ p := by omega
  have hh' : flagsOK n (reprZ p).toNat := by
    rw [hp,Int.toNat_sub]
    exact hc
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (by exact_mod_cast each_nonneg hd hh hh' i) (hv i)

def refutes (n : ℕ) (x : Row) := positive n (x.plus (atom 0)).flip

theorem valid.absurd {v : Fin (n+1) → ℝ} (h : valid v x) (hv : ∀ i, 0 ≤ v i)
    (h₀ : v 0 = 1) (he : refutes (n+1) x) : False := by
  obtain ⟨_,hx,h⟩ := h
  have hn := (hx.plus (at_pos v 0)).flip.nonneg hv he
  linarith

