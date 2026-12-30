module

public import PeakReview.Proofs.QE.Atoms
public import PeakReview.Proofs.Quantifiers

/-! Blocks of unrestricted real variables. A vector quantifier inserts the coordinates in increasing order. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Logic

open Attainable Attainable.QE

abbrev PV := List Poly
abbrev PO := PV × PV

def vec (n : ℕ) (y : List ℝ) (v : PV) : Vec n := fun i => polyValue (v.getD i.val []) y
def ob (n : ℕ) (y : List ℝ) (o : PO) : Observation n := ⟨vec n y o.1,vec n y o.2⟩

theorem list_vec {l : List ℝ} (hl : l.length = n) : ∃ v : Vec n, l = List.ofFn v := by
  subst n;exact ⟨l.get,(List.ofFn_get l).symm⟩

theorem ex_vec (n : ℕ) (y : List ℝ) (d : DNF) :
    Sat y (exN n d) ↔ ∃ v : Vec n, Sat (List.ofFn v ++ y) d := by
  rw [sat_exN]
  constructor
  · rintro ⟨l,hl,h⟩
    obtain ⟨v,rfl⟩ := list_vec hl
    exact ⟨v,h⟩
  rintro ⟨v,h⟩
  exact ⟨_,List.length_ofFn,h⟩

theorem all_vec (n : ℕ) (y : List ℝ) (d : DNF) :
    Sat y (allN n d) ↔ ∀ v : Vec n, Sat (List.ofFn v ++ y) d := by
  rw [sat_allN]
  constructor
  · exact fun h v => h _ List.length_ofFn
  intro h l hl
  obtain ⟨v,rfl⟩ := list_vec hl
  exact h v

theorem every_vec (n : ℕ) (y : List ℝ) (f : ℕ → DNF) :
    Sat y (everyD (List.range n) f) ↔ ∀ i : Fin n, Sat y (f i.val) := by
  simp only [sat_every,List.mem_range]
  exact ⟨fun h i => h _ i.isLt,fun h i hi => h ⟨i,hi⟩⟩

theorem range_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [←List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp

def shift (k : ℕ) (p : Poly) : Poly := p.map fun t => (t.1,t.2.map (k+·))
def move (k : ℕ) (v : PV) : PV := v.map (shift k)
def slide (k : ℕ) (o : PO) : PO := (move k o.1,move k o.2)

@[fun_prop] theorem pr_shift : Primrec (fun p : ℕ × Poly => shift p.1 p.2) := by
  unfold shift;fun_prop
@[fun_prop] theorem pr_move : Primrec (fun p : ℕ × PV => move p.1 p.2) := by
  unfold move;fun_prop
@[fun_prop] theorem pr_slide : Primrec (fun p : ℕ × PO => slide p.1 p.2) := by
  unfold slide;fun_prop

theorem val_shift {w : List ℝ} {k : ℕ} (h : w.length = k) (y : List ℝ) (p : Poly) :
    polyValue (shift k p) (w ++ y) = polyValue p y := by
  have he (j : ℕ) : (w++y).getD (k+j) 0 = y.getD j 0 := by
    rw [List.getD_append_right _ _ _ _ (by omega),h,Nat.add_sub_cancel_left]
  simp only [shift,polyValue,List.map_map,Function.comp_def,he]

theorem get_move (k i : ℕ) (v : PV) : (move k v).getD i [] = shift k (v.getD i []) :=
  (getD_map v i [] [] (shift k) rfl).symm

theorem vec_move {w : List ℝ} {k : ℕ} (h : w.length = k) (n : ℕ) (y : List ℝ) (v : PV) :
    vec n (w ++ y) (move k v) = vec n y v := by
  ext i
  rw [vec,vec,get_move,val_shift h]

theorem ob_slide {w : List ℝ} {k : ℕ} (h : w.length = k) (n : ℕ) (y : List ℝ) (o : PO) :
    ob n (w ++ y) (slide k o) = ob n y o := by
  simp only [ob,slide,vec_move h]

def blockVars (n : ℕ) := (List.range n).map varS
def difference (n : ℕ) := (List.range n).map fun i => subS (varS i) (varS (n+i))

@[fun_prop] theorem pr_block : Primrec blockVars := by unfold blockVars;fun_prop
@[fun_prop] theorem pr_difference : Primrec difference := by unfold difference;fun_prop

@[simp] theorem val_head (v : Vec n) (y : List ℝ) (i : Fin n) :
    polyValue (varS i.val) (List.ofFn v ++ y) = v i := by
  rw [val_var,List.getD_append _ _ _ _ (by simp),List.getD_eq_getElem _ _ (by simp)]
  simp

@[simp] theorem vec_block (v : Vec n) (y : List ℝ) :
    vec n (List.ofFn v ++ y) (blockVars n) = v := by
  ext i
  rw [vec,blockVars,List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map,List.getElem_range,val_head]

@[simp] theorem vec_difference (z u : Vec n) (y : List ℝ) :
    vec n (List.ofFn z ++ (List.ofFn u ++ y)) (difference n) = z-u := by
  ext i
  have e : polyValue (varS (n+i.val)) (List.ofFn z ++ (List.ofFn u ++ y)) = u i := by
    rw [val_var,List.getD_append_right _ _ _ _ (by simp),List.length_ofFn,
      Nat.add_sub_cancel_left,←val_var,val_head]
  rw [vec,difference,List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map,List.getElem_range,val_sub,val_head,e,Pi.sub_apply]

