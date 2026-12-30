module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0039

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case16lllrrllrrlrllrlrrlllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 19 7768) 2 13228) 4 15192) 20 4977) 3 18377) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrlllllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 19 7768) 2 13228) 4 15192) 20 4977) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrllllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 19 7768) 2 13228) 4 15192) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrlllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 19 7768) 2 13228) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 19 7768) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrlllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 7943) 5 16781) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrlllllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 7943) 5 16781) 19 3116) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllllrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllllrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 7943) 5 16781) 19 3116) 2 13228) 20 3247) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllllrrllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllllrrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 7943) 5 16781) 19 3116) 2 13228) 20 3247) 25 16382) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllllrrlrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllllrrlrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 7943) 5 16781) 19 3116) 2 13228) 20 3247) 25 16382) 25 20080) 3 17980) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllllrrlrrllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllllrrlrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 7943) 5 16781) 19 3116) 2 13228) 20 3247) 25 16382) 25 20080) 3 17980) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllllrrlrrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllllrrlrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 7943) 5 16781) 19 3116) 2 13228) 20 3247) 25 16382) 25 20080) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllllrrlrrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllllrrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 7943) 5 16781) 19 3116) 2 13228) 28 44008) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllllrrrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllllrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 7943) 5 16781) 19 3116) 2 13228) 28 44008) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllllrrrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 7943) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrlllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 8400) 5 16781) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllrllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 8400) 5 16781) 28 43044) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllrlrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllrlrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 8400) 5 16781) 28 43044) 19 4141) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllrlrrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllrlrrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 8400) 5 16781) 28 43044) 19 4141) 2 13342) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllrlrrrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllrlrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 8400) 5 16781) 28 43044) 19 4141) 2 13342) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllrlrrrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) 3 19136) 19 8400) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrllrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 94000) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlllllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 3 18377) 28 44715) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlllllllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 3 18377) 28 44715) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 3 18377) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlllllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 1 25887) 20 3553) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrlllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 1 25887) 20 3553) 3 18377) 25 16382) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrllrllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrllrlrllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 1 25887) 20 3553) 3 18377) 25 16382) 25 18614) 4 15192) 3 17540) 5 15847) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrllrlrllllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrllrlrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 1 25887) 20 3553) 3 18377) 25 16382) 25 18614) 4 15192) 3 17540) 5 15847) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrllrlrlllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrllrlrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 1 25887) 20 3553) 3 18377) 25 16382) 25 18614) 4 15192) 3 17540) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrllrlrllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrllrlrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 1 25887) 20 3553) 3 18377) 25 16382) 25 18614) 4 15192) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrllrlrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrllrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 1 25887) 20 3553) 3 18377) 25 16382) 25 18614) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrllrlrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 1 25887) 20 3553) 3 18377) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrllrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 1 25887) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19609) 25 16381) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrlllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrllrlllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19609) 25 16381) 25 18558) 5 15847) 28 72100) 19 6940) 3 17902) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrllrlllllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrllrllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19609) 25 16381) 25 18558) 5 15847) 28 72100) 19 6940) 3 17902) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrllrllllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrllrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19609) 25 16381) 25 18558) 5 15847) 28 72100) 19 6940) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrllrlllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrllrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19609) 25 16381) 25 18558) 5 15847) 28 72100) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrllrllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19609) 25 16381) 25 18558) 5 15847) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrllrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19609) 25 16381) 25 18558) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrllrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19609) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrrlllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19664) 28 71646) 3 17969) 19 7155) 5 15847) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrrlllllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrrllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19664) 28 71646) 3 17969) 19 7155) 5 15847) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrrllllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19664) 28 71646) 3 17969) 19 7155) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrrlllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19664) 28 71646) 3 17969) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrrllrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19664) 28 71646) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrlrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) 20 3060) 4 15192) 3 19664) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrlrrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrllllrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 29 44876) 28 45060) 19 3858) 1 25887) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrllllrrrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 19 4265) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlllrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlllrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 19 4265) 20 3178) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlllrrlData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlllrrrllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 19 4265) 20 3178) 20 5638) 3 19043) 1 25887) 25 16382) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlllrrrllllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlllrrrlllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 19 4265) 20 3178) 20 5638) 3 19043) 1 25887) 25 16382) 25 18217) 3 17926) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlllrrrlllrllData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlllrrrlllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 19 4265) 20 3178) 20 5638) 3 19043) 1 25887) 25 16382) 25 18217) 3 17926) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlllrrrlllrlrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlllrrrlllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 19 4265) 20 3178) 20 5638) 3 19043) 1 25887) 25 16382) 25 18217) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlllrrrlllrrData
  decide +kernel

theorem case16lllrrllrrlrllrlrrrrlllrrrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 2 14285) 29 37154) 5 9875) 5 15170) 29 42041) 28 91776) 5 16781) 19 8741) 2 13228) 19 4265) 20 3178) 20 5638) 3 19043) 1 25887) := by
  apply EmptyBox.test case16lllrrllrrlrllrlrrrrlllrrrllrData
  decide +kernel
