module

public import PeakReview.Proofs.Atlas.R11.Tests0000

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R11

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem done00 : rejects (config 11 0) := EmptyBox.done case00

theorem done01 : rejects (config 11 1) := EmptyBox.done case01

theorem done09 : rejects (config 11 9) := EmptyBox.done case09

theorem done16 : rejects (config 11 16) := EmptyBox.done case16

theorem done24 : rejects (config 11 24) := EmptyBox.done case24

theorem done25 : rejects (config 11 25) := EmptyBox.done case25

theorem done32 : rejects (config 11 32) := EmptyBox.done case32

theorem done33 : rejects (config 11 33) := EmptyBox.done case33

theorem done41 : rejects (config 11 41) := EmptyBox.done case41

theorem done48 : rejects (config 11 48) := EmptyBox.done case48

theorem done56 : rejects (config 11 56) := EmptyBox.done case56

theorem done57 : rejects (config 11 57) := EmptyBox.done case57

theorem checked (j : Fin 64) (h : allowed (config 11 j.val)) : rejects (config 11 j.val) := by
  fin_cases j
  · exact done00
  · exact done01
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done09
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done16
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done24
  · exact done25
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done32
  · exact done33
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done41
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done48
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done56
  · exact done57
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
