module

public import PeakReview.Proofs.SecLeafCode
public import PeakReview.Proofs.SecRoots

/-! Transport successful primitive tests through the exact witness checker on each root and its two descendants. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

abbrev EdgeRule := SecKey → SectionRoot → Simplex 5 → Option (Fin 5 × Fin 5)

def validRule (rule : EdgeRule) : Prop :=
  ∀ z root s ij, rule z root s = some ij → sectionEdge z root s = ij

def geometric : EdgeRule := fun z _ s =>
  if z.family = .capped then none else some (longest s)

theorem geometric_valid : validRule geometric := by
  intro z root s ij h
  unfold geometric at h
  unfold sectionEdge
  split at h
  next => contradiction
  next he => rw [ite_eq_right he]; exact Option.some.inj h

def check (rule : EdgeRule) (z : SecKey) (root : SectionRoot) :
    ℕ → Simplex 5 → SectionWitness → Bool
  | _, s, .leaf m => leaf z root s m
  | 0, _, .split _ _ => false
  | depth+1, s, .split l r =>
    match rule z root s with
    | none => false
    | some (i,j) =>
      let (a,b) := splitEdge s i j
      i != j && check rule z root depth a l && check rule z root depth b r

def verify (rule : EdgeRule) (z : SecKey) : List SectionRoot → List SectionWitness → Bool
  | [], [] => true
  | root::rs, w::ws => check rule z root 8 root.vertices w && verify rule z rs ws
  | _, _ => false

def batch (rule : EdgeRule) (z : SecKey) (ws : List SectionWitness) :=
  !(roots z).isEmpty && verify rule z (roots z) ws

def holds (z : SecKey) :=
  (sectionRoots z).length > 0 ∧ ∀ root ∈ sectionRoots z,
    ∃ w, checkSection z root 8 root.vertices w = true

variable {rule : EdgeRule} {z : SecKey} {root : SectionRoot} {s : Simplex 5}

theorem check_ok (hr : validRule rule) {k : ℕ} {w : SectionWitness}
    (hc : check rule z root k s w = true) : checkSection z root k s w = true := by
  induction w generalizing k s with
  | leaf m =>
    rw [checkSection]
    exact leaf_ok (by rwa [check] at hc)
  | split l r il ir =>
    cases k with
    | zero => rw [check] at hc; contradiction
    | succ k =>
      rw [check] at hc
      cases he : rule z root s with
      | none => rw [he] at hc; contradiction
      | some ij =>
        obtain ⟨i,j⟩ := ij
        rw [he] at hc
        simp only [Bool.and_eq_true] at hc
        rw [checkSection,hr _ _ _ _ he]
        exact Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨hc.1.1,il hc.1.2⟩,ir hc.2⟩

theorem verify_ok (hr : validRule rule) {rs : List SectionRoot} {ws : List SectionWitness}
    (h : verify rule z rs ws = true) :
    ∀ r ∈ rs, ∃ w, checkSection z r 8 r.vertices w = true := by
  induction rs generalizing ws with
  | nil => simp
  | cons r rs ih =>
    cases ws with
    | nil => change false = true at h; contradiction
    | cons w ws =>
      rw [verify,Bool.and_eq_true] at h
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨_,check_ok hr h.1⟩
      exact ih h.2 _ ha

theorem batch_ok (hr : validRule rule) {ws : List SectionWitness} (h : batch rule z ws = true) :
    holds z := by
  unfold holds
  rw [roots_eq]
  rw [batch,Bool.and_eq_true] at h
  refine ⟨?_,verify_ok hr h.2⟩
  have he := h.1
  cases h' : roots z with
  | nil => rw [h'] at he; contradiction
  | cons a l => simp

