module

public import PeakReview.Proofs.ZoneTransfer
public import PeakReview.Proofs.Sparse

/-! A single selected column and one pair of multipliers apply to all the leaf inequalities. -/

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

def side {α : Type} (m : Multiplier) (l : List α) (f : α → ℝ) : ℝ :=
  if m.column = 0 then 0 else (l[m.column-2]?.map f).getD 0

theorem side_map {α β : Type} (m : Multiplier) (l : List α) (h : α → β) (f : β → ℝ) :
    side m (l.map h) f = side m l (fun a => f (h a)) := by
  simp only [side,List.getElem?_map,Option.map_map,Function.comp_def]

theorem side_scale {α : Type} {l : List α} {f h : α → ℝ} (m : Multiplier) (x : ℝ)
    (he : ∀ a, f a = x * h a) : side m l f = x * side m l h := by
  unfold side
  split
  · exact (mul_zero _).symm
  cases l[m.column-2]? with
  | none => exact (mul_zero _).symm
  | some a => exact he a

theorem side_zip {α : Type} {l u : List α} (m : Multiplier) (he : l.length = u.length)
    (op : α → α → α) (f : α → ℝ) (hf : ∀ a b, f (op a b) = f a + f b) :
    side m (List.zipWith op l u) f = side m l f + side m u f := by
  simp only [side,List.getElem?_zipWith]
  split
  · simp
  by_cases h : m.column-2 < l.length
  · rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (he ▸ h : m.column-2 < u.length)]
    exact hf _ _
  rw [List.getElem?_eq_none (by omega : l.length ≤ m.column-2),
    List.getElem?_eq_none (by omega : u.length ≤ m.column-2)]
  simp

def useCol (m : Multiplier) (k : ℕ) := m.column = 0 ∨ m.column - 2 < k

def cost (m : Multiplier) (x y g : ℝ) :=
  x + ((m.dNum:ℝ)/m.dDen)*y + ((m.zNum:ℝ)/m.zDen)*g

theorem cost_scale (m : Multiplier) (x y g t : ℝ) :
    cost m (t*x) (t*y) (t*g) = t*cost m x y g := by unfold cost;ring

structure Accepted (z : SecKey) (root : SectionRoot) (s : Simplex 5) (m : Multiplier) : Prop where
  alt : m.alternate = true → z.allowAlt = true
  d : 0 < m.dDen
  zpos : 0 < m.zDen
  znum : 0 ≤ m.zNum
  reserved : m.column ≠ 1
  aux : m.column = 0 → m.zNum = 0
  tests : ∀ row ∈ sectionForms z root m.alternate s, positiveCombination m row = true

theorem accepted (h : sectionLeaf z root s m = true) : Accepted z root s m := by
  simp only [sectionLeaf,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h,hd,hz,hp,hr,hn⟩,_⟩,ht⟩ := h
  exact ⟨fun he => h.resolve_left (by simp [he]),hd,hz,hp,hr,hn,ht⟩

theorem Accepted.aux_eq (h : Accepted z root s m) (hc : useCol m (extras z w).length) :
    sectionAux z w m.column = some (side m (extras z w) id) := by
  rw [auxiliary,side,ite_eq_right h.reserved]
  split
  · rfl
  next hn =>
    rw [List.getElem?_eq_getElem (hc.resolve_left hn)]
    rfl

theorem Accepted.combine (h : Accepted z root s m) (hv : ∀ i, 0 ≤ v i)
    {f g : Poly5} {l : List Poly5} (hc : positiveCombination m (f :: g :: l) = true) :
    useCol m l.length ∧
    0 ≤ cost m (f.value v) (g.value v) (side m l fun p => p.value v) := by
  let opt := if m.column = 0 then some (0:Poly5) else l[m.column-2]?
  have hex : ∃ p, opt = some p ∧
      (SP.byInt (m.dDen*m.zDen) f + SP.byInt (m.dNum*m.zDen) g +
        SP.byInt (m.zNum*m.dDen) p).nonneg = true := by
    dsimp only [positiveCombination] at hc
    cases he : opt with
    | none => unfold opt at he;rw [he] at hc;contradiction
    | some p =>
      refine ⟨p,rfl,?_⟩
      unfold opt at he
      rw [he] at hc
      exact (Bool.and_eq_true_iff.mp hc).2
  obtain ⟨p,he,hn⟩ := hex
  have hp : useCol m l.length ∧ side m l (fun a => a.value v) = p.value v := by
    unfold opt at he
    by_cases hz : m.column = 0
    · rw [ite_eq_left hz] at he
      rw [←Option.some.inj he]
      exact ⟨.inl hz,by simp only [side,ite_eq_left hz,Sparse.num 0,Nat.cast_zero]⟩
    rw [ite_eq_right hz] at he
    exact ⟨.inr (List.getElem?_eq_some_iff.mp he).choose,
      by rw [side,ite_eq_right hz,he];rfl⟩
  refine ⟨hp.1,?_⟩
  have ht := Sparse.nonneg hn hv
  simp only [Sparse.add,Sparse.byInt,Int.cast_mul] at ht
  have hd : 0 < (m.dDen:ℝ) := by exact_mod_cast h.d
  have hz : 0 < (m.zDen:ℝ) := by exact_mod_cast h.zpos
  rw [hp.2,cost]
  field_simp
  linarith

