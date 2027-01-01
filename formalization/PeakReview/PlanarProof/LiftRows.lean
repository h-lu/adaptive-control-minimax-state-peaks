module

public import PeakReview.Proofs.DualLookup

/-! A leaf may additionally use the product of any affine input inequality
and either boundary inequality of the current box.  Both factors are read
from the original lists and the branch path.  A nonlinear row in the
affine slot yields only the zero inequality. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Lift
open Mesh.Dual

def affine : Quad → Option Lin
  | .line x => some x
  | .add x y => Option.map₂ Lin.add (affine x) (affine y)
  | .sub x y => Option.map₂ Lin.sub (affine x) (affine y)
  | .times k x => (affine x).map (Lin.times k)
  | .prod _ _ => none

def linear : List Quad → ℕ → Lin
  | [],_ => Lin.times 0 (.var 0)
  | x::xs,j => bif Nat.beq j 0 then (affine x).getD (Lin.times 0 (.var 0))
               else linear xs (Nat.sub j 1)

variable {p : Mesh.Dual.Point} {b : Box} {l : List Quad}

theorem affine_eq (p : Mesh.Dual.Point) (x : Quad) {v : Lin} (h : affine x = some v) :
    v.val p = x.val p := by
  induction x generalizing v with
  | line x => cases h; rfl
  | prod x y => contradiction
  | add x y hx hy =>
    rw [affine] at h
    cases he : affine x <;> cases hf : affine y <;> rw [he,hf] at h <;> cases h
    exact congrArg₂ (· + ·) (hx he) (hy hf)
  | sub x y hx hy =>
    rw [affine] at h
    cases he : affine x <;> cases hf : affine y <;> rw [he,hf] at h <;> cases h
    exact congrArg₂ (· - ·) (hx he) (hy hf)
  | times k x hx =>
    rw [affine] at h
    cases he : affine x <;> rw [he] at h <;> cases h
    exact congrArg (fun a : ℝ => k*a) (hx he)

theorem linear_ok (hl : Satisfies p l) (j : ℕ) : 0 ≤ (linear l j).val p := by
  induction l generalizing j with
  | nil => simp [linear,Lin.val]
  | cons q qs ih =>
    rw [linear,Bool.cond_eq_ite]
    split
    · cases he : affine q
      · simp [Lin.val]
      rw [Option.getD_some,affine_eq _ _ he]
      exact hl q (by simp)
    exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) _

def product (b : Box) (e : ℕ) (u : Lin) :=
  orientRow (up e) ((((Lin.var (idx e)).prod u).times scale).plus (u.row.times (b e)).flip)

theorem product_ok (hp : Proper p) (hb : Inside p b) {e : ℕ} (he : e < 64)
    {u : Lin} (hu : 0 ≤ u.val p) : Good p (product b e u) := by
  have h := ((Lin.prod_den hp (Lin.var (idx e)) u).times scale).plus
    (((Lin.row_den p u).times (b e)).flip)
  rw [Lin.val,Nat.mod_eq_of_lt (index_lt he),← mul_assoc,← sub_eq_add_neg,← sub_mul] at h
  have hx := mul_nonneg (hb e he) hu
  unfold product orientRow
  cases ht : up e <;> rw [ht] at hx
  · exact ⟨_,h,hx⟩
  rw [ite_eq_left rfl,neg_mul] at hx
  exact ⟨_,h.flip,hx⟩

def getRow (l : List Quad) (b : Box) (k : ℕ) : Row :=
  bif Nat.blt k 4672 then getS (pick l) b k
  else strictRow (Nat.mod k 64) (fun e =>
    strictRow (Nat.div (Nat.sub k 4672) 64) (fun i => product b e (linear l i)))

def weighted (l : List Quad) (b : Box) (k : ℕ) :=
  (strictRow (Nat.land k 32767) (getRow l b)).times
    (Nat.shiftLeft (Nat.land (Nat.shiftRight k 21) 8796093022207)
      (Nat.land (Nat.shiftRight k 15) 63))

def addTerms (l : List Quad) (b : Box) : ℕ → ℕ → Row → Row
  | 0,_,r => r
  | j+1,k,r => strictRow (Nat.shiftRight k 64) (fun q =>
    addTerms l b j q (r.plus (weighted l b k)))

def check (l : List Quad) : Plan → Box → Bool
  | .tip k,b => Row.refutes count (addTerms l b (Nat.land k 255) (Nat.shiftRight k 8) Row.blank)
  | .cut i v a c,b => check l a (setHi b i v) && check l c (setLo b i v)

variable (hp : Proper p) (hl : Satisfies p l)
include hp hl

theorem get_ok (hb : Inside p b) (k : ℕ) : Good p (getRow l b k) := by
  simp only [getRow,Bool.cond_eq_ite,strictRow_eq]
  split
  · rw [getS_eq]
    exact Mesh.Dual.get_ok hp (hl.sound hp) hb _
  exact product_ok hp hb (Nat.mod_lt _ (by decide)) (linear_ok hl _)

theorem sum_ok (hb : Inside p b) {x : Row} (hx : Good p x) (n k : ℕ) :
    Good p (addTerms l b n k x) := by
  induction n generalizing k x with
  | zero => exact hx
  | succ j ih =>
    rw [addTerms,strictRow_eq]
    apply ih
    unfold weighted
    rw [strictRow_eq]
    exact hx.plus ((get_ok hp hl hb _).times _)

theorem check_ok {a : Plan} (hb : Inside p b) (he : check l a b) : False := by
  induction a generalizing b with
  | tip k => exact refute hp (sum_ok hp hl hb (Row.blank_ok _) _ _) he
  | cut i v a c il ir =>
    rw [check,Bool.and_eq_true] at he
    exact (hb.split i v).elim (fun h => il h he.1) (fun h => ir h he.2)

omit hp hl in
theorem test {c : Directions.Case} (a : Plan) (he : check (Directions.table c) a b) :
    Directions.EmptyBox c b :=
  fun _ hp hl hb => check_ok hp hl hb he

end StatePeaks.Proof.PlanarProof.Lift
