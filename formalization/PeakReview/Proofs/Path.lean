module

public import Statement

/-! Chronological histories, prefix consistency and compilation of observation rules. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

@[simp] theorem last_snoc (h : List (Vec n)) (z : Vec n) :
    lastState (h ++ [z]) = z := List.getLastD_concat

@[simp] theorem last_singleton (x : Vec n) : lastState [x] = x := rfl

variable (K : Policy n) (A : Plant n) (w : Noise n) (x : Vec n) (t : ℕ)

@[simp] theorem path_length : (path K A w x t).length = t + 1 := by
  induction t <;> simp_all [path]

@[simp] theorem path_ne : path K A w x t ≠ [] := by
  exact List.ne_nil_of_length_pos (by simp)

@[simp] theorem path_head : (path K A w x t).head? = some x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [path, List.head?_append_of_ne_nil _ (path_ne K A w x t), ih]

@[simp] theorem state_zero : state K A w x 0 = x := rfl

theorem state_succ :
    state K A w x (t+1) = A *ᵥ state K A w x t + K (path K A w x t) + w t := by
  rw [state, path, last_snoc]; rfl

theorem path_succ :
    path K A w x (t+1) = path K A w x t ++ [state K A w x (t+1)] := by
  rw [state_succ, path]; rfl

theorem path_noise_congr {v : Noise n} (h : ∀ j, j < t → w j = v j) :
    path K A w x t = path K A v x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [path, path, ih fun j hj => h j (by omega), h t (by omega)]

theorem segment_succ (v : ℕ → Vec n) :
    segment v (t+1) = segment v t ++ [v (t+1)] := by
  simp only [segment, List.range_succ (n := t+1), List.map_append, List.map_singleton]

@[simp] theorem segment_last (v : ℕ → Vec n) : lastState (segment v t) = v t := by
  cases t with
  | zero => rfl
  | succ t => rw [segment_succ, last_snoc]

@[simp] theorem segment_ne (v : ℕ → Vec n) : segment v t ≠ [] := by
  simp [segment]

theorem path_eq_segment : path K A w x t = segment (state K A w x) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [path_succ, segment_succ, ih]

theorem path_take {s : ℕ} (hs : s ≤ t) :
    (path K A w x t).take (s+1) = path K A w x s := by
  induction t, hs using Nat.le_induction with
  | base => exact List.take_of_length_le (by simp)
  | succ t ht ih =>
    rw [path_succ, List.take_append_of_le_length (by simp [ht]), ih]

theorem undated_eq (U : Dated n) (h : List (Vec n)) (hh : h.length = t+1) :
    undated U h = U t (fun i => h[i.val]'(by omega)) := by
  cases h with
  | nil => simp at hh
  | cons y l =>
    simp only [List.length_cons, Nat.succ.injEq] at hh
    subst t
    rfl

theorem feedback : Claim.feedback := by
  intro n
  constructor
  · intro U
    funext t h
    unfold dated
    rw [undated_eq t U _ (List.length_ofFn ..)]
    congr 1
    funext i
    rw [List.getElem_ofFn]
  intro K
  have hk : ∀ h : List (Vec n), h ≠ [] → undated (dated K) h = K h := by
    rintro (_|⟨y,l⟩) hn
    · contradiction
    · simp only [undated, dated, List.ofFn_get]
  refine ⟨hk, ?_⟩
  intro A w x t
  induction t with
  | zero => rfl
  | succ t ih => rw [path, path, ih, hk _ (path_ne K A w x t)]

theorem past_snoc {h : List (Vec n)} (hn : h ≠ []) (z : Vec n) :
    past K (h ++ [z]) = past K h ++ [⟨lastState h, z - K h⟩] := by
  have hl := List.length_pos_iff.mpr hn
  have e : h.length - 1 + 1 = h.length := by omega
  unfold past
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  conv => lhs; arg 2; rw [← e, List.range_succ]
  rw [List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro j hj
    replace hj := List.mem_range.mp hj
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.take_append_of_le_length (by omega)]
  · rw [List.getElem?_append_left (by omega), e, List.getElem?_append_right le_rfl,
      List.take_append_of_le_length le_rfl, List.take_length, Nat.sub_self]
    simp only [lastState, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    rfl

theorem rows_snoc (F : Rows n) {h : List (Vec n)} (hn : h ≠ []) (z : Vec n) :
    rowsAt F K (h ++ [z]) = update (rowsAt F K h) (lastState h) (z - K h) := by
  unfold rowsAt
  rw [past_snoc K hn]
  ext i a
  simp only [posterior, update, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
    or_imp, forall_and, forall_eq, and_assoc]

@[simp] theorem rows_singleton (F : Rows n) : rowsAt F K [x] = F := by
  ext i a
  simp [rowsAt, posterior, past]

def record (R : List (Observation n) → Vec n → Vec n) (h : List (Vec n)) :=
  (List.range (h.length - 1)).foldl (fun a j =>
    let u := h[j]?.getD 0
    a ++ [Observation.mk u (h[j+1]?.getD 0 - R a u)]) []

theorem record_snoc (R : List (Observation n) → Vec n → Vec n)
    {h : List (Vec n)} (hn : h ≠ []) (z : Vec n) :
    record R (h ++ [z]) = record R h ++ [⟨lastState h, z - fromRule R h⟩] := by
  have hl := List.length_pos_iff.mpr hn
  have e : h.length - 1 + 1 = h.length := by omega
  let f := fun (l : List (Vec n)) (a : List (Observation n)) (j : ℕ) =>
    let u := l[j]?.getD 0
    a ++ [Observation.mk u (l[j+1]?.getD 0 - R a u)]
  have hfold : ∀ (l : List ℕ), (∀ j ∈ l, j+1 < h.length) → ∀ a,
      l.foldl (f (h ++ [z])) a = l.foldl (f h) a := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons j l ih =>
      intro hj a
      have h' := hj j (by simp)
      rw [List.foldl_cons, List.foldl_cons, ih (fun i hi => hj i (by simp [hi]))]
      simp only [f, List.getElem?_append_left (show j < h.length by omega),
        List.getElem?_append_left h']
  change (List.range ((h ++ [z]).length - 1)).foldl (f (h ++ [z])) [] = _
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  conv => lhs; arg 3; rw [← e, List.range_succ]
  rw [List.foldl_append, hfold (List.range (h.length - 1)) (by intro j hj; replace hj := List.mem_range.mp hj; omega)]
  rw [List.foldl_cons, List.foldl_nil]
  dsimp only [f]
  rw [List.getElem?_append_left (show h.length - 1 < h.length by omega), e,
    List.getElem?_append_right le_rfl, Nat.sub_self, fromRule, lastState,
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  rfl

theorem compile : Claim.compile := by
  intro n R h
  have hr : record R h = past (fromRule R) h := by
    induction h using List.reverseRecOn with
    | nil => rfl
    | append_singleton h z ih =>
      by_cases hn : h = []
      · subst h; rfl
      rw [record_snoc R hn, past_snoc _ hn, ih]
  change R (record R h) _ = _
  rw [hr]

