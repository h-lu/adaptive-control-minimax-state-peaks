module

public import PeakReview.PlanarProof.SectionScanProof

/-! Divide a list of roots and a list of witnesses at the same index.
The original depth and each leaf test remain unchanged. -/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.SectionBlocks
open Sparse.Pack.Section

variable {rule : EdgeRule} {z : SecKey} {rs rt : List SectionRoot} {ws wt : List SectionWitness}

theorem concat (h : verify rule z rs ws) (k : verify rule z rt wt) :
    verify rule z (rs ++ rt) (ws ++ wt) := by
  induction rs generalizing ws with
  | nil =>
    cases ws
    · exact k
    contradiction
  | cons a as ih =>
    cases ws with
    | nil => contradiction
    | cons b bs =>
      rw [verify,Bool.and_eq_true] at h
      rw [List.cons_append,List.cons_append,verify,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩

theorem split (n : ℕ) (h : Scan.scan rule z (rs.take n) (ws.take n))
    (k : Scan.scan rule z (rs.drop n) (ws.drop n)) : Scan.scan rule z rs ws := by
  rw [Scan.scan_eq] at h k ⊢
  simpa only [List.take_append_drop] using concat h k

theorem nonempty (h : verify rule z rs ws) (k : ws.isEmpty = false) :
    (!rs.isEmpty) = true := by
  cases rs
  · cases ws <;> contradiction
  rfl

theorem all (hr : validRule rule) (h : Scan.scan rule z (Lattice.pieces z) ws) (k : ws.isEmpty = false) : Sparse.Pack.Section.holds z := by
  rw [Lattice.pieces_eq,Scan.scan_eq] at h
  exact batch_ok hr <| Bool.and_eq_true_iff.mpr ⟨nonempty h k,h⟩

theorem chunk {i : ℕ} (h : Scan.scan geometric z (Lattice.chunk z i) ws) (k : ws.isEmpty = false) :
    complete z i := by
  rw [Lattice.chunk_eq,Scan.scan_eq] at h
  exact piece_ok <| Bool.and_eq_true_iff.mpr ⟨nonempty h k,h⟩

end StatePeaks.Proof.PlanarProof.SectionBlocks
