module

public import PeakReview.Proofs.Projection

/-! Geometry of stored strips, and the actual memory transition along a causal play. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Store

variable {A : Plant 2} {w : Noise 2} {m : Memory} {f : Files} {B : Rows 2}
  {k l t : ℕ} {step : Step} {v : Point}

theorem seen_iff : inside (seen z a) p ↔ |p ⬝ᵥ z-a| ≤ 1 := by
  rw [inside,seen,abs_le]
  constructor <;> rintro ⟨h,h'⟩ <;> dsimp at * <;> constructor <;> linarith

@[simp] theorem blank_ok (p : Point) : inside blank p := by simp [inside,blank]

@[simp] theorem read_initial (D : ℝ) : readRows (initialFiles D) = prior 2 D := by
  ext i p
  simp [readRows,initialFiles,readFile,prior,box,abs_le]

theorem closed (s : Strip) : IsClosed {p : Point | inside s p} :=
  isClosed_Icc.preimage (continuous_id.dotProduct (continuous_const (y := s.normal)))

theorem convex (s : Strip) : Convex ℝ {p : Point | inside s p} :=
  (convex_Icc s.lo s.hi).linear_preimage
    ⟨⟨fun p => p ⬝ᵥ s.normal,fun _ _ => add_dotProduct ..⟩, fun c p => smul_dotProduct c p s.normal⟩

theorem file_descr (f : File) :
    readFile f = Set.Icc f.lo f.hi ∩ ({p | inside f.first p} ∩
      ({p | inside f.second p} ∩ {p | inside f.third p})) := by
  ext p
  simp only [readFile,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Icc,Pi.le_def,forall_and]

theorem file_compact (f : File) : IsCompact (readFile f) := by
  rw [file_descr]
  exact isCompact_Icc.inter_right ((closed _).inter ((closed _).inter (closed _)))

theorem file_convex (f : File) : Convex ℝ (readFile f) := by
  rw [file_descr]
  exact (convex_Icc _ _).inter ((convex _).inter ((convex _).inter (convex _)))

theorem file_good (ha : fits (readRows f) A) (hs : ∀ i, readRows f i ⊆ box 2 D) :
    good D (readRows f) :=
  fun i => ⟨⟨_,ha i⟩,file_compact _,file_convex _,hs i⟩

theorem current {h : List Point} (hh : h ≠ []) (D : ℝ) (step : Step) (v : Point) :
    memory D step (h++[v]) = step (memory D step h) v := by
  rw [memory,List.drop_append_of_le_length (List.length_pos_iff.mpr hh),List.foldl_append]
  rfl

def atStep (D : ℝ) (step : Step) (A : Plant 2) (w : Noise 2) (t : ℕ) :=
  memory D step (path (online D step) A w 0 t)

def pos (D : ℝ) (step : Step) (A : Plant 2) (w : Noise 2) (t : ℕ) :=
  state (online D step) A w 0 t

def saved (D : ℝ) (step : Step) (A : Plant 2) (w : Noise 2) (t : ℕ) :=
  readRows (atStep D step A w t).files

theorem initial_step (D : ℝ) (step : Step) (A : Plant 2) (w : Noise 2) :
    atStep D step A w 0 = fresh D 0 := rfl

theorem initial (D : ℝ) (step : Step) (A : Plant 2) (w : Noise 2) :
    saved D step A w 0 = prior 2 D := read_initial _

theorem next (D : ℝ) (step : Step) (A : Plant 2) (w : Noise 2) (t : ℕ) :
    atStep D step A w (t+1) = step (atStep D step A w t) (pos D step A w (t+1)) := by
  rw [atStep,path_succ,current (path_ne _ _ _ _ _)]
  rfl

theorem play (D : ℝ) (step : Step) (A : Plant 2) (w : Noise 2) (t : ℕ) :
    pos D step A w (t+1) = A *ᵥ pos D step A w t + (atStep D step A w t).u + w t := by
  rw [pos,state_succ]
  rfl

theorem stored_z (hz : ∀ m v, (step m v).z = v) (D : ℝ) (A : Plant 2) (w : Noise 2) (t : ℕ) :
    (atStep D step A w t).z = pos D step A w t := by
  cases t with
  | zero => rfl
  | succ t => rw [next,hz]

theorem next_strip (hz : ∀ m v, (step m v).z = v) (hw : legal w) (D : ℝ)
    (A : Plant 2) (t : ℕ) (i) :
    inside (seen (atStep D step A w t).z (pos D step A w (t+1) i-(atStep D step A w t).u i))
      (A i) := by
  rw [seen_iff,stored_z hz,play]
  change |A i ⬝ᵥ _ - (A i ⬝ᵥ _ + _ + _ - _)| ≤ 1
  rw [show A i ⬝ᵥ pos D step A w t - (A i ⬝ᵥ pos D step A w t+(atStep D step A w t).u i+
    w t i-(atStep D step A w t).u i) = -w t i by ring,abs_neg]
  exact (norm_iff zero_le_one).mp (hw t) i

