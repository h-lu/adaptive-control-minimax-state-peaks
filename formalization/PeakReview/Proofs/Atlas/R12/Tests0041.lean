module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0041

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrlrllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) 3 17672) 5 17929) 19 8701) 4 18102) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrlrllrlrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrlrllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) 3 17672) 5 17929) 19 8701) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrlrllrrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrlrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) 3 17672) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrlrlrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) 4 17448) 2 13155) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrlrrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) 25 16425) 25 18661) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrlrrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrlrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4962) 5 17149) 1 25887) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrlrrrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4983) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrrlData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrllrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) 20 3335) 3 18604) 19 4983) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrllrrrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 14110) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrlrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) 20 3290) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrlllData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) 20 3290) 3 18631) 19 4895) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrllrllData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrllrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) 20 3290) 3 18631) 19 4895) 5 17141) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrllrlrlData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrllrlrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) 20 3290) 3 18631) 19 4895) 5 17141) 1 21332) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrllrlrrlData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrllrlrrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) 20 3290) 3 18631) 19 4895) 5 17141) 1 21332) 4 17448) 25 17537) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrllrlrrrllData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrllrlrrrlrllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) 20 3290) 3 18631) 19 4895) 5 17141) 1 21332) 4 17448) 25 17537) 25 20027) 3 17687) 1 27965) 5 17924) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrllrlrrrlrllllData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrllrlrrrlrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) 20 3290) 3 18631) 19 4895) 5 17141) 1 21332) 4 17448) 25 17537) 25 20027) 3 17687) 1 27965) 5 17924) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrllrlrrrlrlllrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrllrlrrrlrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) 20 3290) 3 18631) 19 4895) 5 17141) 1 21332) 4 17448) 25 17537) 25 20027) 3 17687) 1 27965) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrllrlrrrlrllrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrllrlrrrlrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) 20 3290) 3 18631) 19 4895) 5 17141) 1 21332) 4 17448) 25 17537) 25 20027) 3 17687) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrllrlrrrlrlrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrllrlrrrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) 20 3290) 3 18631) 19 4895) 5 17141) 1 21332) 4 17448) 25 17537) 25 20027) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrllrlrrrlrrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrllrlrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) 20 3290) 3 18631) 19 4895) 5 17141) 1 21332) 4 17448) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrllrlrrrrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) 20 3290) 3 18631) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrllrrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) 2 13563) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrlrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrlrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) 5 15753) 28 32231) 28 55092) 2 15081) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrlrrrrData
  decide +kernel

theorem case16lllrrllrrlrlrrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) 4 16320) 29 28728) 29 39042) 5 11261) 28 86662) := by
  apply EmptyBox.test case16lllrrllrrlrlrrrrrData
  decide +kernel

theorem case16lllrrllrrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 4 14375) 20 7781) := by
  apply EmptyBox.test case16lllrrllrrlrrData
  decide +kernel

theorem case16lllrrllrrrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) := by
  apply EmptyBox.test case16lllrrllrrrlllData
  decide +kernel

theorem case16lllrrllrrrllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) := by
  apply EmptyBox.test case16lllrrllrrrllrllData
  decide +kernel

theorem case16lllrrllrrrllrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 5 15646) := by
  apply EmptyBox.test case16lllrrllrrrllrlrlData
  decide +kernel

theorem case16lllrrllrrrllrlrrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 5 15646) 4 12469) 3 23881) 11 9870) := by
  apply EmptyBox.test case16lllrrllrrrllrlrrlllData
  decide +kernel

theorem case16lllrrllrrrllrlrrllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 5 15646) 4 12469) 3 23881) 11 9870) 11 22275) 28 24497) := by
  apply EmptyBox.test case16lllrrllrrrllrlrrllrllData
  decide +kernel

theorem case16lllrrllrrrllrlrrllrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 5 15646) 4 12469) 3 23881) 11 9870) 11 22275) 28 24497) 2 14720) := by
  apply EmptyBox.test case16lllrrllrrrllrlrrllrlrlData
  decide +kernel

theorem case16lllrrllrrrllrlrrllrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 5 15646) 4 12469) 3 23881) 11 9870) 11 22275) 28 24497) 2 14720) := by
  apply EmptyBox.test case16lllrrllrrrllrlrrllrlrrData
  decide +kernel

theorem case16lllrrllrrrllrlrrllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 5 15646) 4 12469) 3 23881) 11 9870) 11 22275) := by
  apply EmptyBox.test case16lllrrllrrrllrlrrllrrData
  decide +kernel

theorem case16lllrrllrrrllrlrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 5 15646) 4 12469) 3 23881) := by
  apply EmptyBox.test case16lllrrllrrrllrlrrlrData
  decide +kernel

theorem case16lllrrllrrrllrlrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 5 15646) 4 12469) := by
  apply EmptyBox.test case16lllrrllrrrllrlrrrData
  decide +kernel

theorem case16lllrrllrrrllrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) := by
  apply EmptyBox.test case16lllrrllrrrllrrlData
  decide +kernel

theorem case16lllrrllrrrllrrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 28 105054) 5 15646) := by
  apply EmptyBox.test case16lllrrllrrrllrrrllData
  decide +kernel

theorem case16lllrrllrrrllrrrlrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 28 105054) 5 15646) 4 12462) 3 23881) 11 9875) := by
  apply EmptyBox.test case16lllrrllrrrllrrrlrlllData
  decide +kernel

theorem case16lllrrllrrrllrrrlrllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 28 105054) 5 15646) 4 12462) 3 23881) 11 9875) 11 22223) 2 14720) := by
  apply EmptyBox.test case16lllrrllrrrllrrrlrllrllData
  decide +kernel

theorem case16lllrrllrrrllrrrlrllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 28 105054) 5 15646) 4 12462) 3 23881) 11 9875) 11 22223) 2 14720) := by
  apply EmptyBox.test case16lllrrllrrrllrrrlrllrlrData
  decide +kernel

theorem case16lllrrllrrrllrrrlrllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 28 105054) 5 15646) 4 12462) 3 23881) 11 9875) 11 22223) := by
  apply EmptyBox.test case16lllrrllrrrllrrrlrllrrData
  decide +kernel

theorem case16lllrrllrrrllrrrlrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 28 105054) 5 15646) 4 12462) 3 23881) := by
  apply EmptyBox.test case16lllrrllrrrllrrrlrlrData
  decide +kernel

theorem case16lllrrllrrrllrrrlrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 28 105054) 5 15646) 4 12462) 3 25505) 2 14167) := by
  apply EmptyBox.test case16lllrrllrrrllrrrlrrllData
  decide +kernel

theorem case16lllrrllrrrllrrrlrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 28 105054) 5 15646) 4 12462) 3 25505) 2 14167) := by
  apply EmptyBox.test case16lllrrllrrrllrrrlrrlrData
  decide +kernel

theorem case16lllrrllrrrllrrrlrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 28 105054) 5 15646) 4 12462) 3 25505) := by
  apply EmptyBox.test case16lllrrllrrrllrrrlrrrData
  decide +kernel

theorem case16lllrrllrrrllrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 5 11008) 28 58641) 20 4041) 28 105054) := by
  apply EmptyBox.test case16lllrrllrrrllrrrrData
  decide +kernel

theorem case16lllrrllrrrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 20 3270) := by
  apply EmptyBox.test case16lllrrllrrrlrlData
  decide +kernel

theorem case16lllrrllrrrlrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 20 3270) 2 14110) := by
  apply EmptyBox.test case16lllrrllrrrlrrlData
  decide +kernel

theorem case16lllrrllrrrlrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) 4 14375) 20 3270) 2 14110) := by
  apply EmptyBox.test case16lllrrllrrrlrrrData
  decide +kernel

theorem case16lllrrllrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) 5 6116) 2 12463) 3 21129) 20 8914) := by
  apply EmptyBox.test case16lllrrllrrrrData
  decide +kernel

theorem case16lllrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 27681) := by
  apply EmptyBox.test case16lllrrlrData
  decide +kernel

theorem case16lllrrrllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 25475) 20 8753) 29 27624) 29 9652) := by
  apply EmptyBox.test case16lllrrrllllData
  decide +kernel

theorem case16lllrrrlllrllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 25475) 20 8753) 29 27624) 29 9652) 5 26988) 4 15653) 5 23635) 2 13494) := by
  apply EmptyBox.test case16lllrrrlllrllllData
  decide +kernel

theorem case16lllrrrlllrlllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 25475) 20 8753) 29 27624) 29 9652) 5 26988) 4 15653) 5 23635) 2 13494) 4 13340) := by
  apply EmptyBox.test case16lllrrrlllrlllrlData
  decide +kernel

theorem case16lllrrrlllrlllrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 4 11023) 5 19005) 3 25475) 20 8753) 29 27624) 29 9652) 5 26988) 4 15653) 5 23635) 2 13494) 4 13340) 28 93440) 5 21690) := by
  apply EmptyBox.test case16lllrrrlllrlllrrllData
  decide +kernel
