module

public import PeakReview.Proofs.Atlas.R15.Tests0000

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R15

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem done00 : rejects (config 15 0) := EmptyBox.done case00

theorem done01 : rejects (config 15 1) := EmptyBox.done case01

theorem done03 : rejects (config 15 3) := EmptyBox.done case03

theorem done04 : rejects (config 15 4) := EmptyBox.done case04

theorem done06 : rejects (config 15 6) := EmptyBox.done case06

theorem done07 : rejects (config 15 7) := EmptyBox.done case07

theorem done11 : rejects (config 15 11) := EmptyBox.done case11

theorem done15 : rejects (config 15 15) := EmptyBox.done case15

theorem done20 : rejects (config 15 20) := EmptyBox.done case20

theorem done22 : rejects (config 15 22) := EmptyBox.done case22

theorem done30 : rejects (config 15 30) := EmptyBox.done case30

theorem done31 : rejects (config 15 31) := EmptyBox.done case31

theorem done32 : rejects (config 15 32) := EmptyBox.done case32

theorem done33 : rejects (config 15 33) := EmptyBox.done case33

theorem done41 : rejects (config 15 41) := EmptyBox.done case41

theorem done43 : rejects (config 15 43) := EmptyBox.done case43

theorem done48 : rejects (config 15 48) := EmptyBox.done case48

theorem done52 : rejects (config 15 52) := EmptyBox.done case52

theorem done56 : rejects (config 15 56) := EmptyBox.done case56

theorem done57 : rejects (config 15 57) := EmptyBox.done case57

theorem done59 : rejects (config 15 59) := EmptyBox.done case59

theorem done60 : rejects (config 15 60) := EmptyBox.done case60

theorem done62 : rejects (config 15 62) := EmptyBox.done case62

theorem done63 : rejects (config 15 63) := EmptyBox.done case63

theorem checked (j : Fin 64) (h : allowed (config 15 j.val)) : rejects (config 15 j.val) := by
  fin_cases j
  · exact done00
  · exact done01
  · contradiction
  · exact done03
  · exact done04
  · contradiction
  · exact done06
  · exact done07
  · contradiction
  · contradiction
  · contradiction
  · exact done11
  · contradiction
  · contradiction
  · contradiction
  · exact done15
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done20
  · contradiction
  · exact done22
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done30
  · exact done31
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
  · exact done43
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done48
  · contradiction
  · contradiction
  · contradiction
  · exact done52
  · contradiction
  · contradiction
  · contradiction
  · exact done56
  · exact done57
  · contradiction
  · exact done59
  · exact done60
  · contradiction
  · exact done62
  · exact done63
