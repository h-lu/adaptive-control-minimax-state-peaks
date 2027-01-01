module

public import PeakReview.PlanarProof.SectionBlocks
public import PeakReview.Proofs.SecRule

/-!
Four capped roots have three successive left splits.  Certify each actual
choice on the corresponding simplex separately.  This keeps the computation
of the preceding conflict search out of the arguments of the next search.
-/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Staged
open Sparse.Pack.Section

def left (s : Simplex 5) := (splitEdge s 0 3).1

def atDepth : ℕ → Simplex 5 → Simplex 5
  | 0, s => s
  | n+1, s => left (atDepth n s)

def choice (z : SecKey) (rs : List SectionRoot) (n : ℕ) : Bool :=
  rs.head?.any fun r => controlled z r (atDepth n r.vertices) == some (0,3)

def shape : SectionWitness → Bool
  | .split (.split (.split (.leaf _) (.leaf _)) (.leaf _)) (.leaf _) => true
  | _ => false

def leaves (z : SecKey) (rs : List SectionRoot) (ws : List SectionWitness) : Bool :=
  match rs, ws with
  | r::_, w::_ => shape w && Scan.inspect (fun _ _ _ => some (0,3)) z r 8 r.vertices w
  | _, _ => false

variable {z : SecKey} {rs : List SectionRoot} {ws : List SectionWitness}

theorem one (a : choice z rs 0) (b : choice z rs 1) (c : choice z rs 2)
    (h : leaves z rs ws) :
    Scan.scan controlled z (rs.take 1) (ws.take 1) := by
  cases rs with
  | nil => contradiction
  | cons r rs =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      simp only [choice, List.head?_cons, Option.any_some, beq_iff_eq, atDepth, left] at a b c
      rw [leaves, Bool.and_eq_true] at h
      obtain ⟨hw, ht⟩ := h
      unfold shape at hw
      split at hw
      · simp only [List.take_succ_cons, List.take_zero, Scan.scan, Bool.and_true]
        simp only [Scan.inspect, a, b, c] at ht ⊢
        exact ht
      contradiction

/-- Preserve the unchanged checks on both sides of the staged root. -/
theorem atIndex (i : ℕ)
    (before : Scan.scan controlled z (rs.take i) (ws.take i))
    (a : choice z (rs.drop i) 0) (b : choice z (rs.drop i) 1)
    (c : choice z (rs.drop i) 2) (h : leaves z (rs.drop i) (ws.drop i))
    (tail : Scan.scan controlled z (rs.drop (i+1)) (ws.drop (i+1))) :
    Scan.scan controlled z rs ws := by
  refine SectionBlocks.split i before (SectionBlocks.split 1 (one a b c h) ?_)
  simpa only [List.drop_drop] using tail

end StatePeaks.Proof.PlanarProof.Staged
