module

public import PeakReview.Proofs.DualPlan

/-! The constraint language used by the finite proof. A product is formed only from two affine expressions, in the original variables including the constant coordinate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Dual


inductive Lin where
  | var (i : ℕ)
  | add (x y : Lin)
  | sub (x y : Lin)
  | times (k : ℕ) (x : Lin)

namespace Lin

instance : Add Lin := ⟨add⟩
instance : Sub Lin := ⟨sub⟩
instance : SMul ℕ Lin := ⟨times⟩

def val (p : Point) : Lin → ℝ
  | .var i => p (i%32)
  | .add x y => val p x + val p y
  | .sub x y => val p x - val p y
  | .times k x => k * val p x

def build (r : ℕ → Row) : Lin → Row
  | .var i => r (Nat.mod i 32)
  | .add x y => (build r x).plus (build r y)
  | .sub x y => (build r x).plus (build r y).flip
  | .times k x => (build r x).times k

theorem build_den {p : Point} {r : ℕ → Row} {a : ℝ}
    (h : ∀ i, i < 32 → Means p (r i) (a*p i)) (x : Lin) :
    Means p (build r x) (a*val p x) := by
  induction x with
  | var i => exact h _ (Nat.mod_lt _ (by decide))
  | add x y hx hy =>
    rw [val,build,mul_add]
    exact hx.plus hy
  | sub x y hx hy =>
    rw [val,build,mul_sub,sub_eq_add_neg]
    exact hx.plus hy.flip
  | times k x hx =>
    rw [val,build,mul_left_comm]
    exact hx.times k

def row := build Row.atom

theorem row_den (p : Point) (x : Lin) : Means p x.row (val p x) := by
  have h (i) (hi : i < 32) : Means p (Row.atom i) (1*p i) := by rw [one_mul];exact single p hi
  simpa only [one_mul,row] using build_den h x

def timesRow (i j : ℕ) : Row :=
  bif Nat.beq i 0 then Row.atom j
  else bif Nat.beq j 0 then Row.atom i else Row.atom (pair i j)

theorem timesRow_den {p : Point} (hp : Proper p) {i j : ℕ} (hi : i < 32) (hj : j < 32) :
    Means p (timesRow i j) (p i * p j) := by
  simp only [timesRow,Bool.cond_eq_ite,Nat.beq_eq]
  split
  next he => subst i;rw [hp.one,one_mul];exact single p hj
  split
  next he => subst j;rw [hp.one,mul_one];exact single p hi
  exact pair_den p hi hj

def prod (x y : Lin) : Row :=
  build (fun i => build (fun j => timesRow i j) x) y

theorem prod_den {p : Point} (hp : Proper p) (x y : Lin) : Means p (prod x y) (val p x * val p y) := by
  apply build_den
  intro i hi
  rw [mul_comm]
  apply build_den
  exact fun j hj => timesRow_den hp hi hj

end Lin

inductive Quad where
  | line (x : Lin)
  | prod (x y : Lin)
  | add (x y : Quad)
  | sub (x y : Quad)
  | times (k : ℕ) (x : Quad)

namespace Quad

instance : Add Quad := ⟨add⟩
instance : Sub Quad := ⟨sub⟩
instance : SMul ℕ Quad := ⟨times⟩

def val (p : Point) : Quad → ℝ
  | .line x => x.val p
  | .prod x y => x.val p * y.val p
  | .add x y => val p x + val p y
  | .sub x y => val p x - val p y
  | .times k x => k * val p x

def row : Quad → Row
  | .line x => x.row
  | .prod x y => x.prod y
  | .add x y => x.row.plus y.row
  | .sub x y => x.row.plus y.row.flip
  | .times k x => x.row.times k

theorem row_den {p : Point} (hp : Proper p) (x : Quad) : Means p x.row (val p x) := by
  induction x with
  | line x => exact Lin.row_den p x
  | prod x y => exact Lin.prod_den hp x y
  | add x y hx hy => exact hx.plus hy
  | sub x y hx hy => rw [val,sub_eq_add_neg];exact hx.plus hy.flip
  | times k x hx => exact hx.times k

end Quad

def Satisfies (p : Point) (l : List Quad) := ∀ q ∈ l, 0 ≤ q.val p

def pick : List Quad → ℕ → Row
  | [],_ => Row.blank
  | q::l,i => bif Nat.beq i 0 then q.row else pick l (Nat.sub i 1)

theorem Satisfies.sound {p : Point} {l : List Quad} (h : Satisfies p l) (hp : Proper p) : Sound p (pick l) := by
  intro i
  induction l generalizing i with
  | nil => exact Row.blank_ok _
  | cons q l ih =>
    simp only [pick,Bool.cond_eq_ite]
    split
    · exact ⟨_,Quad.row_den hp q,h q (by simp)⟩
    exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) _

theorem infeasible {p : Point} {l : List Quad} {b : Box} {a : Plan}
    (hp : Proper p) (h : Satisfies p l) (hb : Inside p b) (he : run (pick l) a b) : False :=
  run_ok hp (h.sound hp) hb he

