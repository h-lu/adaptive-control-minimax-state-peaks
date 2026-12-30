module

public import Statement

/-! Positive denominators and two natural numerators for kernel reduction of rational interval tests. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace FastBox

structure Fr where
  p : ℕ
  n : ℕ
  d : ℕ
  pos : 0 < d

namespace Fr

def val (x : Fr) : ℚ := ((x.p : ℚ)-x.n)/x.d

def lit (a : ℕ) : Fr := ⟨a,0,1,Nat.zero_lt_one⟩

instance (a : ℕ) : OfNat Fr a := ⟨lit a⟩

instance : Add Fr := ⟨fun x y => ⟨x.p*y.d+y.p*x.d,x.n*y.d+y.n*x.d,x.d*y.d,
  Nat.mul_pos x.pos y.pos⟩⟩
instance : Sub Fr := ⟨fun x y => ⟨x.p*y.d+y.n*x.d,x.n*y.d+y.p*x.d,x.d*y.d,
  Nat.mul_pos x.pos y.pos⟩⟩
instance : Mul Fr := ⟨fun x y => ⟨x.p*y.p+x.n*y.n,x.p*y.n+x.n*y.p,x.d*y.d,
  Nat.mul_pos x.pos y.pos⟩⟩
instance : Div Fr := ⟨fun x y =>
  if h : y.n < y.p then
    ⟨x.p*y.d,x.n*y.d,x.d*(y.p-y.n),Nat.mul_pos x.pos (Nat.sub_pos_of_lt h)⟩
  else if h : y.p < y.n then
    ⟨x.n*y.d,x.p*y.d,x.d*(y.n-y.p),Nat.mul_pos x.pos (Nat.sub_pos_of_lt h)⟩
  else 0⟩

instance : LE Fr := ⟨fun x y => x.p*y.d+y.n*x.d ≤ x.n*y.d+y.p*x.d⟩
instance : LT Fr := ⟨fun x y => x.p*y.d+y.n*x.d < x.n*y.d+y.p*x.d⟩
instance (x y : Fr) : Decidable (x ≤ y) := Nat.decLe _ _
instance (x y : Fr) : Decidable (x < y) := Nat.decLt _ _
instance : Min Fr := ⟨fun x y => if x ≤ y then x else y⟩
instance : Max Fr := ⟨fun x y => if x ≤ y then y else x⟩

variable (x y : Fr)

theorem positive : 0 < (x.d : ℚ) := by exact_mod_cast x.pos

@[simp] theorem lit_val (a : ℕ) : (lit a).val = a := by simp [lit,val]
@[simp] theorem num (a : ℕ) : (OfNat.ofNat a : Fr).val = (a : ℚ) := lit_val a

@[simp] theorem add : (x+y).val = x.val+y.val := by
  change (((↑(x.p*y.d+y.p*x.d) : ℚ)-↑(x.n*y.d+y.n*x.d))/↑(x.d*y.d)) = _
  simp only [val,Nat.cast_add,Nat.cast_mul]
  have := x.positive
  have := y.positive
  field_simp
  ring

@[simp] theorem sub : (x-y).val = x.val-y.val := by
  change (((↑(x.p*y.d+y.n*x.d) : ℚ)-↑(x.n*y.d+y.p*x.d))/↑(x.d*y.d)) = _
  simp only [val,Nat.cast_add,Nat.cast_mul]
  have := x.positive
  have := y.positive
  field_simp
  ring

@[simp] theorem mul : (x*y).val = x.val*y.val := by
  change (((↑(x.p*y.p+x.n*y.n) : ℚ)-↑(x.p*y.n+x.n*y.p))/↑(x.d*y.d)) = _
  simp only [val,Nat.cast_add,Nat.cast_mul,div_mul_div_comm]
  ring

@[simp] theorem div : (x/y).val = x.val/y.val := by
  conv_lhs => unfold HDiv.hDiv instHDiv instDiv
  dsimp only
  split
  next h =>
    simp only [val,Nat.cast_mul,Nat.cast_sub h.le,div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
    ring
  next h =>
    split
    next h' =>
      simp only [val,Nat.cast_mul,Nat.cast_sub h'.le,div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
      rw [show (y.n : ℚ)-y.p = -((y.p : ℚ)-y.n) by ring,
        mul_neg,div_neg_eq_neg_div,← neg_div]
      ring
    next h' =>
      have hh : y.p = y.n := by omega
      rw [num]
      simp [val,hh]

@[simp] theorem le : x ≤ y ↔ x.val ≤ y.val := by
  change x.p*y.d+y.n*x.d ≤ x.n*y.d+y.p*x.d ↔ _
  rw [val,val,div_le_div_iff₀ x.positive y.positive]
  have hc : x.p*y.d+y.n*x.d ≤ x.n*y.d+y.p*x.d ↔
      (x.p : ℚ)*y.d+(y.n : ℚ)*x.d ≤ (x.n : ℚ)*y.d+(y.p : ℚ)*x.d := by norm_cast
  rw [hc,sub_mul,sub_mul]
  constructor <;> intro h <;> linarith

@[simp] theorem lt : x < y ↔ x.val < y.val := by
  change x.p*y.d+y.n*x.d < x.n*y.d+y.p*x.d ↔ _
  rw [val,val,div_lt_div_iff₀ x.positive y.positive]
  have hc : x.p*y.d+y.n*x.d < x.n*y.d+y.p*x.d ↔
      (x.p : ℚ)*y.d+(y.n : ℚ)*x.d < (x.n : ℚ)*y.d+(y.p : ℚ)*x.d := by norm_cast
  rw [hc,sub_mul,sub_mul]
  constructor <;> intro h <;> linarith

@[simp] theorem min_val : (min x y).val = min x.val y.val := by
  change (if x ≤ y then x else y).val = _
  simp only [min_def,le,apply_ite val]

@[simp] theorem max_val : (max x y).val = max x.val y.val := by
  change (if x ≤ y then y else x).val = _
  simp only [max_def,le,apply_ite val]

end Fr

