module

public import PeakReview.Proofs.Atlas.R14.Part0011
public import PeakReview.Proofs.Atlas.R14.Tests0012

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R14

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case60llllr : EmptyBox (config 14 60) (setLo (setHi (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 20 6202) 29 53771) :=
  EmptyBox.join 4 11023 case60llllrl case60llllrr

theorem case60llll : EmptyBox (config 14 60) (setHi (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 20 6202) :=
  EmptyBox.join 29 53771 case60lllll case60llllr

theorem case60lll : EmptyBox (config 14 60) (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) :=
  EmptyBox.join 20 6202 case60llll case60lllr

theorem case60ll : EmptyBox (config 14 60) (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) :=
  EmptyBox.join 20 14060 case60lll case60llr

theorem case60lrl : EmptyBox (config 14 60) (setHi (setLo (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) :=
  EmptyBox.join 29 48790 case60lrll case60lrlr

theorem case60lr : EmptyBox (config 14 60) (setLo (setHi (seed (config 14 60)) 5 15473) 4 19005) :=
  EmptyBox.join 20 14060 case60lrl case60lrr

theorem case60l : EmptyBox (config 14 60) (setHi (seed (config 14 60)) 5 15473) :=
  EmptyBox.join 4 19005 case60ll case60lr

theorem case60 : EmptyBox (config 14 60) (seed (config 14 60)) :=
  EmptyBox.join 5 15473 case60l case60r

theorem done60 : rejects (config 14 60) := EmptyBox.done case60

theorem checked (j : Fin 64) (h : allowed (config 14 j.val)) : rejects (config 14 j.val) := by
  fin_cases j
  · exact done00
  · contradiction
  · contradiction
  · contradiction
  · exact done04
  · contradiction
  · contradiction
  · contradiction
  · exact done08
  · contradiction
  · contradiction
  · contradiction
  · exact done12
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done20
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done28
  · contradiction
  · contradiction
  · contradiction
  · exact done32
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done40
  · contradiction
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
  · exact done52
  · contradiction
  · contradiction
  · contradiction
  · exact done56
  · contradiction
  · contradiction
  · contradiction
  · exact done60
  · contradiction
  · contradiction
  · contradiction
