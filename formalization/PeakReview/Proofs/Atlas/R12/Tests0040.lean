module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0040

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case16lllrrllrrlrllrlrrrrlllrrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 19 4265) 20 3178) 20 5638) 3 19043) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlllrrrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlllrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 19 4265) 20 3178) 20 5638) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlllrrrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 20 3834) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 20 3834) 3 18377) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrlrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 20 3834) 3 18377) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrlrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 20 2637) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 20 2637) 19 5755) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrlrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrlrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 20 2637) 19 5755) 1 25887) 5 17715) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrlrrllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrlrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 20 2637) 19 5755) 1 25887) 5 17715) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrlrrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrlrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 20 2637) 19 5755) 1 25887) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrlrrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 19 5755) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 19 5755) 20 3863) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrrrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrrrrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 19 5755) 20 3863) 3 18693) 1 25887) 25 16382) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrrrrlllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrrrrllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 19 5755) 20 3863) 3 18693) 1 25887) 25 16382) 25 18196) 3 17723) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrrrrllrllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrrrrllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 19 5755) 20 3863) 3 18693) 1 25887) 25 16382) 25 18196) 3 17723) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrrrrllrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrrrrllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 19 5755) 20 3863) 3 18693) 1 25887) 25 16382) 25 18196) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrrrrllrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrrrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 19 5755) 20 3863) 3 18693) 1 25887) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrrrrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlrrrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 28 42109) 2 13228) 19 5755) 20 3863) 3 18693) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlrrrrrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrrData
  decide +kernel

theorem case16lllrrllrrlrllrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 28 84532) 29 37729) := by
  apply EmptyBox.test case16lllrrllrrlrllrrllData
  decide +kernel

theorem case16lllrrllrrlrllrrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 28 84532) 29 37729) 5 11224) := by
  apply EmptyBox.test case16lllrrllrrlrllrrlrlData
  decide +kernel

theorem case16lllrrllrrlrllrrlrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 28 84532) 29 37729) 5 11224) 19 8931) 5 15737) := by
  apply EmptyBox.test case16lllrrllrrlrllrrlrrllData
  decide +kernel

theorem case16lllrrllrrlrllrrlrrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 28 84532) 29 37729) 5 11224) 19 8931) 5 15737) 28 32068) := by
  apply EmptyBox.test case16lllrrllrrlrllrrlrrlrlData
  decide +kernel

theorem case16lllrrllrrlrllrrlrrlrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 28 84532) 29 37729) 5 11224) 19 8931) 5 15737) 28 32068) 19 3324) := by
  apply EmptyBox.test case16lllrrllrrlrllrrlrrlrrlData
  decide +kernel

theorem case16lllrrllrrlrllrrlrrlrrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 28 84532) 29 37729) 5 11224) 19 8931) 5 15737) 28 32068) 19 3324) 3 19136) := by
  apply EmptyBox.test case16lllrrllrrlrllrrlrrlrrrlData
  decide +kernel

theorem case16lllrrllrrlrllrrlrrlrrrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 28 84532) 29 37729) 5 11224) 19 8931) 5 15737) 28 32068) 19 3324) 3 19136) 20 3134) := by
  apply EmptyBox.test case16lllrrllrrlrllrrlrrlrrrrlData
  decide +kernel

theorem case16lllrrllrrlrllrrlrrlrrrrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 28 84532) 29 37729) 5 11224) 19 8931) 5 15737) 28 32068) 19 3324) 3 19136) 20 3134) 2 15167) := by
  apply EmptyBox.test case16lllrrllrrlrllrrlrrlrrrrrlData
  decide +kernel

theorem case16lllrrllrrlrllrrlrrlrrrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 28 84532) 29 37729) 5 11224) 19 8931) 5 15737) 28 32068) 19 3324) 3 19136) 20 3134) 2 15167) := by
  apply EmptyBox.test case16lllrrllrrlrllrrlrrlrrrrrrData
  decide +kernel

theorem case16lllrrllrrlrllrrlrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 28 84532) 29 37729) 5 11224) 19 8931) := by
  apply EmptyBox.test case16lllrrllrrlrllrrlrrrData
  decide +kernel

theorem case16lllrrllrrlrllrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 28 84532) := by
  apply EmptyBox.test case16lllrrllrrlrllrrrData
  decide +kernel

theorem case16lllrrllrrlrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) := by
  apply EmptyBox.test case16lllrrllrrlrlrlData
  decide +kernel

theorem case16lllrrllrrlrlrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) := by
  apply EmptyBox.test case16lllrrllrrlrlrrlData
  decide +kernel

theorem case16lllrrllrrlrlrrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrlData
  decide +kernel

theorem case16lllrrllrrlrlrrrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrllData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrlData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrlllData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrllData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 4 17448) 2 13155) 25 16382) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrllllData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrlllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 4 17448) 2 13155) 25 16382) 25 19929) 3 17672) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrlllrllData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrlllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 4 17448) 2 13155) 25 16382) 25 19929) 3 17672) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrlllrlrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrlllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 4 17448) 2 13155) 25 16382) 25 19929) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrlllrrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 4 17448) 2 13155) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrllrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 4 17448) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrlrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrllData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrlllllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) 20 6114) 3 17672) 5 17929) 3 17131) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrlllllllData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrllllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) 20 6114) 3 17672) 5 17929) 3 17131) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrllllllrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrlllllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) 20 6114) 3 17672) 5 17929) 20 4348) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrlllllrlData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrlllllrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) 20 6114) 3 17672) 5 17929) 20 4348) 3 17131) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrlllllrrlData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrlllllrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) 20 6114) 3 17672) 5 17929) 20 4348) 3 17131) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrlllllrrrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) 20 6114) 3 17672) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrllllrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) 20 6114) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrlllrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrllrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrlrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) 3 17672) 5 17929) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrlrlllData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrlrllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) 3 17672) 5 17929) 19 8701) 4 18102) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrlrllrllData
  decide +kernel
