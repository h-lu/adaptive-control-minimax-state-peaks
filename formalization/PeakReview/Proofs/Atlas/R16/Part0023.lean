module

public import PeakReview.Proofs.Atlas.R16.Part0011
public import PeakReview.Proofs.Atlas.R16.Tests0012
public import PeakReview.Proofs.Atlas.R16.Tests0013
public import PeakReview.Proofs.Atlas.R16.Tests0014
public import PeakReview.Proofs.Atlas.R16.Tests0015
public import PeakReview.Proofs.Atlas.R16.Tests0016
public import PeakReview.Proofs.Atlas.R16.Tests0017
public import PeakReview.Proofs.Atlas.R16.Tests0018
public import PeakReview.Proofs.Atlas.R16.Tests0019
public import PeakReview.Proofs.Atlas.R16.Tests0020
public import PeakReview.Proofs.Atlas.R16.Tests0021
public import PeakReview.Proofs.Atlas.R16.Tests0022
public import PeakReview.Proofs.Atlas.R16.Tests0023

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case11rlrlrlllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 2 29799) :=
  EmptyBox.join 5 26988 case11rlrlrlllrll case11rlrlrlllrlr

theorem case11rlrlrlllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) :=
  EmptyBox.join 2 29799 case11rlrlrlllrl case11rlrlrlllrr

theorem case11rlrlrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) :=
  EmptyBox.join 2 23265 case11rlrlrllll case11rlrlrlllr

theorem case11rlrlrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) :=
  EmptyBox.join 28 71239 case11rlrlrlll case11rlrlrllr

theorem case11rlrlrlrllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 2 27491) 5 26988) 29 17615) 29 24605) :=
  EmptyBox.join 5 23635 case11rlrlrlrllrrl case11rlrlrlrllrrr

theorem case11rlrlrlrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 2 27491) 5 26988) 29 17615) :=
  EmptyBox.join 29 24605 case11rlrlrlrllrl case11rlrlrlrllrr

theorem case11rlrlrlrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 2 27491) 5 26988) :=
  EmptyBox.join 29 17615 case11rlrlrlrlll case11rlrlrlrllr

theorem case11rlrlrlrlrllrrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 2 27491) 5 26988) 2 21049) 20 15082) 3 9819) 29 20299) 29 26161) 28 61742) :=
  EmptyBox.join 2 18995 case11rlrlrlrlrllrrlll case11rlrlrlrlrllrrllr

theorem case11rlrlrlrlrllrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 2 27491) 5 26988) 2 21049) 20 15082) 3 9819) 29 20299) 29 26161) :=
  EmptyBox.join 28 61742 case11rlrlrlrlrllrrll case11rlrlrlrlrllrrlr

theorem case11rlrlrlrlrllrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 2 27491) 5 26988) 2 21049) 20 15082) 3 9819) 29 20299) 29 26161) :=
  EmptyBox.join 28 60784 case11rlrlrlrlrllrrrl case11rlrlrlrlrllrrrr

theorem case11rlrlrlrlrllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 2 27491) 5 26988) 2 21049) 20 15082) 3 9819) 29 20299) :=
  EmptyBox.join 29 26161 case11rlrlrlrlrllrrl case11rlrlrlrlrllrrr

theorem case11rlrlrlrlrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 2 27491) 5 26988) 2 21049) 20 15082) 3 9819) :=
  EmptyBox.join 29 20299 case11rlrlrlrlrllrl case11rlrlrlrlrllrr

theorem case11rlrlrlrlrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 2 27491) 5 26988) 2 21049) 20 15082) :=
  EmptyBox.join 3 9819 case11rlrlrlrlrlll case11rlrlrlrlrllr

theorem case11rlrlrlrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 2 27491) 5 26988) 2 21049) :=
  EmptyBox.join 20 15082 case11rlrlrlrlrll case11rlrlrlrlrlr

theorem case11rlrlrlrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 2 27491) 5 26988) :=
  EmptyBox.join 2 21049 case11rlrlrlrlrl case11rlrlrlrlrr

theorem case11rlrlrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 2 27491) :=
  EmptyBox.join 5 26988 case11rlrlrlrll case11rlrlrlrlr

theorem case11rlrlrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) :=
  EmptyBox.join 2 27491 case11rlrlrlrl case11rlrlrlrr

theorem case11rlrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) :=
  EmptyBox.join 4 26988 case11rlrlrll case11rlrlrlr

theorem case11rlrlrrlllllllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 20 15065) 2 23794) 29 53532) 4 23635) 20 10242) 3 9840) :=
  EmptyBox.join 2 20682 case11rlrlrrlllllllrl case11rlrlrrlllllllrr

theorem case11rlrlrrlllllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 20 15065) 2 23794) 29 53532) 4 23635) 20 10242) :=
  EmptyBox.join 3 9840 case11rlrlrrllllllll case11rlrlrrlllllllr

theorem case11rlrlrrllllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 20 15065) 2 23794) 29 53532) 4 23635) :=
  EmptyBox.join 20 10242 case11rlrlrrlllllll case11rlrlrrllllllr

theorem case11rlrlrrlllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 20 15065) 2 23794) 29 53532) :=
  EmptyBox.join 4 23635 case11rlrlrrllllll case11rlrlrrlllllr

theorem case11rlrlrrllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 20 15065) 2 23794) :=
  EmptyBox.join 29 53532 case11rlrlrrlllll case11rlrlrrllllr

theorem case11rlrlrrlllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 20 15065) 2 23794) 29 53532) 3 11674) :=
  EmptyBox.join 29 42352 case11rlrlrrlllrlrl case11rlrlrrlllrlrr

theorem case11rlrlrrlllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 20 15065) 2 23794) 29 53532) :=
  EmptyBox.join 3 11674 case11rlrlrrlllrll case11rlrlrrlllrlr

theorem case11rlrlrrlllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 20 15065) 2 23794) :=
  EmptyBox.join 29 53532 case11rlrlrrlllrl case11rlrlrrlllrr

theorem case11rlrlrrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 20 15065) :=
  EmptyBox.join 2 23794 case11rlrlrrllll case11rlrlrrlllr

theorem case11rlrlrrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) :=
  EmptyBox.join 20 15065 case11rlrlrrlll case11rlrlrrllr

theorem case11rlrlrrlrrlllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 3 10331) 29 53532) 20 16376) 2 24382) 2 21023) :=
  EmptyBox.join 4 23635 case11rlrlrrlrrlllrl case11rlrlrrlrrlllrr

theorem case11rlrlrrlrrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 3 10331) 29 53532) 20 16376) 2 24382) :=
  EmptyBox.join 2 21023 case11rlrlrrlrrllll case11rlrlrrlrrlllr

theorem case11rlrlrrlrrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 3 10331) 29 53532) 20 16376) :=
  EmptyBox.join 2 24382 case11rlrlrrlrrlll case11rlrlrrlrrllr

theorem case11rlrlrrlrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 3 10331) 29 53532) :=
  EmptyBox.join 20 16376 case11rlrlrrlrrll case11rlrlrrlrrlr

theorem case11rlrlrrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) 3 10331) :=
  EmptyBox.join 29 53532 case11rlrlrrlrrl case11rlrlrrlrrr

theorem case11rlrlrrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 5 26172) :=
  EmptyBox.join 3 10331 case11rlrlrrlrl case11rlrlrrlrr

theorem case11rlrlrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) :=
  EmptyBox.join 5 26172 case11rlrlrrll case11rlrlrrlr

theorem case11rlrlrrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 29 66299) :=
  EmptyBox.join 5 26988 case11rlrlrrrll case11rlrlrrrlr

theorem case11rlrlrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) :=
  EmptyBox.join 29 66299 case11rlrlrrrl case11rlrlrrrr

theorem case11rlrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) :=
  EmptyBox.join 4 26988 case11rlrlrrl case11rlrlrrr

theorem case11rlrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) :=
  EmptyBox.join 29 34257 case11rlrlrl case11rlrlrr

theorem case11rlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) :=
  EmptyBox.join 3 5717 case11rlrll case11rlrlr

theorem case11rlr : EmptyBox (config 16 11) (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) :=
  EmptyBox.join 29 80151 case11rlrl case11rlrr

theorem case11rl : EmptyBox (config 16 11) (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) :=
  EmptyBox.join 4 19005 case11rll case11rlr

theorem case11r : EmptyBox (config 16 11) (setLo (seed (config 16 11)) 5 19005) :=
  EmptyBox.join 20 23233 case11rl case11rr

theorem case11 : EmptyBox (config 16 11) (seed (config 16 11)) :=
  EmptyBox.join 5 19005 case11l case11r

theorem done11 : rejects (config 16 11) := EmptyBox.done case11

theorem case15llllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 66597) 5 4867) 20 5307) :=
  EmptyBox.join 4 6393 case15lllllllll case15llllllllr

theorem case15lllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 66597) 5 4867) :=
  EmptyBox.join 20 5307 case15llllllll case15lllllllr

theorem case15llllllrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 66597) 5 4867) 4 4745) 3 2876) :=
  EmptyBox.join 29 30846 case15llllllrrrl case15llllllrrrr

theorem case15llllllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 66597) 5 4867) 4 4745) :=
  EmptyBox.join 3 2876 case15llllllrrl case15llllllrrr

theorem case15llllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 66597) 5 4867) :=
  EmptyBox.join 4 4745 case15llllllrl case15llllllrr

theorem case15llllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 66597) :=
  EmptyBox.join 5 4867 case15lllllll case15llllllr

theorem case15lllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) :=
  EmptyBox.join 29 66597 case15llllll case15lllllr

theorem case15llllrlllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 80749) 20 6626) 2 23265) 5 6217) :=
  EmptyBox.join 2 20375 case15llllrlllrl case15llllrlllrr

theorem case15llllrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 80749) 20 6626) 2 23265) :=
  EmptyBox.join 5 6217 case15llllrllll case15llllrlllr

theorem case15llllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 80749) 20 6626) :=
  EmptyBox.join 2 23265 case15llllrlll case15llllrllr

theorem case15llllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 80749) :=
  EmptyBox.join 20 6626 case15llllrll case15llllrlr

theorem case15llllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) :=
  EmptyBox.join 29 80749 case15llllrl case15llllrr

theorem case15llll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) :=
  EmptyBox.join 3 9503 case15lllll case15llllr

theorem case15lllrllllllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 20 7139) 2 26470) 29 27533) :=
  EmptyBox.join 3 6881 case15lllrllllllllrl case15lllrllllllllrr

theorem case15lllrllllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 20 7139) 2 26470) :=
  EmptyBox.join 29 27533 case15lllrlllllllll case15lllrllllllllr

theorem case15lllrlllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 20 7139) :=
  EmptyBox.join 2 26470 case15lllrllllllll case15lllrlllllllr

theorem case15lllrllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) :=
  EmptyBox.join 20 7139 case15lllrlllllll case15lllrllllllr

theorem case15lllrlllllrllrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 3 2860) 20 6936) 4 13708) 29 27533) :=
  EmptyBox.join 2 19274 case15lllrlllllrllrllrl case15lllrlllllrllrllrr

theorem case15lllrlllllrllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 3 2860) 20 6936) 4 13708) :=
  EmptyBox.join 29 27533 case15lllrlllllrllrlll case15lllrlllllrllrllr

theorem case15lllrlllllrllrlrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 3 2860) 20 6936) 4 13708) 29 27533) 5 8953) 19 8367) :=
  EmptyBox.join 29 37221 case15lllrlllllrllrlrrlll case15lllrlllllrllrlrrllr

theorem case15lllrlllllrllrlrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 3 2860) 20 6936) 4 13708) 29 27533) 5 8953) :=
  EmptyBox.join 19 8367 case15lllrlllllrllrlrrll case15lllrlllllrllrlrrlr

theorem case15lllrlllllrllrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 3 2860) 20 6936) 4 13708) 29 27533) :=
  EmptyBox.join 5 8953 case15lllrlllllrllrlrrl case15lllrlllllrllrlrrr

theorem case15lllrlllllrllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 3 2860) 20 6936) 4 13708) :=
  EmptyBox.join 29 27533 case15lllrlllllrllrlrl case15lllrlllllrllrlrr

theorem case15lllrlllllrllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 3 2860) 20 6936) :=
  EmptyBox.join 4 13708 case15lllrlllllrllrll case15lllrlllllrllrlr

theorem case15lllrlllllrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 3 2860) :=
  EmptyBox.join 20 6936 case15lllrlllllrllrl case15lllrlllllrllrr

theorem case15lllrlllllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) :=
  EmptyBox.join 3 2860 case15lllrlllllrlll case15lllrlllllrllr

theorem case15lllrlllllrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 20 6450) 4 13211) :=
  EmptyBox.join 5 8995 case15lllrlllllrlrlll case15lllrlllllrlrllr

theorem case15lllrlllllrlrlrrrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 20 6450) 4 13211) 29 27533) 20 3015) 5 9065) 3 12358) :=
  EmptyBox.join 2 19876 case15lllrlllllrlrlrrrrll case15lllrlllllrlrlrrrrlr

theorem case15lllrlllllrlrlrrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 20 6450) 4 13211) 29 27533) 20 3015) 5 9065) :=
  EmptyBox.join 3 12358 case15lllrlllllrlrlrrrrl case15lllrlllllrlrlrrrrr

theorem case15lllrlllllrlrlrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 20 6450) 4 13211) 29 27533) 20 3015) :=
  EmptyBox.join 5 9065 case15lllrlllllrlrlrrrl case15lllrlllllrlrlrrrr

theorem case15lllrlllllrlrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 20 6450) 4 13211) 29 27533) :=
  EmptyBox.join 20 3015 case15lllrlllllrlrlrrl case15lllrlllllrlrlrrr

theorem case15lllrlllllrlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 20 6450) 4 13211) :=
  EmptyBox.join 29 27533 case15lllrlllllrlrlrl case15lllrlllllrlrlrr

theorem case15lllrlllllrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) 20 6450) :=
  EmptyBox.join 4 13211 case15lllrlllllrlrll case15lllrlllllrlrlr

theorem case15lllrlllllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) 3 9443) :=
  EmptyBox.join 20 6450 case15lllrlllllrlrl case15lllrlllllrlrr

theorem case15lllrlllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) 2 23265) :=
  EmptyBox.join 3 9443 case15lllrlllllrll case15lllrlllllrlr

theorem case15lllrlllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 5 6393) :=
  EmptyBox.join 2 23265 case15lllrlllllrl case15lllrlllllrr

theorem case15lllrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) :=
  EmptyBox.join 5 6393 case15lllrllllll case15lllrlllllr

theorem case15lllrllllrlrllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) 19 10986) 29 35595) :=
  EmptyBox.join 4 17597 case15lllrllllrlrllrlll case15lllrllllrlrllrllr

theorem case15lllrllllrlrllrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) 19 10986) 29 35595) 3 2600) :=
  EmptyBox.join 2 18451 case15lllrllllrlrllrlrrl case15lllrllllrlrllrlrrr

theorem case15lllrllllrlrllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) 19 10986) 29 35595) :=
  EmptyBox.join 3 2600 case15lllrllllrlrllrlrl case15lllrllllrlrllrlrr

theorem case15lllrllllrlrllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) 19 10986) :=
  EmptyBox.join 29 35595 case15lllrllllrlrllrll case15lllrllllrlrllrlr

theorem case15lllrllllrlrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) :=
  EmptyBox.join 19 10986 case15lllrllllrlrllrl case15lllrllllrlrllrr

theorem case15lllrllllrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) :=
  EmptyBox.join 29 27533 case15lllrllllrlrlll case15lllrllllrlrllr

theorem case15lllrllllrlrlrrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) 20 4448) 20 1945) 3 11863) 4 17094) :=
  EmptyBox.join 5 9078 case15lllrllllrlrlrrlrlll case15lllrllllrlrlrrlrllr

theorem case15lllrllllrlrlrrlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) 20 4448) 20 1945) 3 11863) 4 17094) :=
  EmptyBox.join 1 25887 case15lllrllllrlrlrrlrlrl case15lllrllllrlrlrrlrlrr

theorem case15lllrllllrlrlrrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) 20 4448) 20 1945) 3 11863) :=
  EmptyBox.join 4 17094 case15lllrllllrlrlrrlrll case15lllrllllrlrlrrlrlr

theorem case15lllrllllrlrlrrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) 20 4448) 20 1945) :=
  EmptyBox.join 3 11863 case15lllrllllrlrlrrlrl case15lllrllllrlrlrrlrr

theorem case15lllrllllrlrlrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) 20 4448) :=
  EmptyBox.join 20 1945 case15lllrllllrlrlrrll case15lllrllllrlrlrrlr

theorem case15lllrllllrlrlrrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) 20 4448) 1 25887) 3 13411) :=
  EmptyBox.join 5 8712 case15lllrllllrlrlrrrlll case15lllrllllrlrlrrrllr

theorem case15lllrllllrlrlrrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) 20 4448) 1 25887) :=
  EmptyBox.join 3 13411 case15lllrllllrlrlrrrll case15lllrllllrlrlrrrlr

theorem case15lllrllllrlrlrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) 20 4448) :=
  EmptyBox.join 1 25887 case15lllrllllrlrlrrrl case15lllrllllrlrlrrrr

theorem case15lllrllllrlrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) 29 27533) :=
  EmptyBox.join 20 4448 case15lllrllllrlrlrrl case15lllrllllrlrlrrr

theorem case15lllrllllrlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) 3 8589) :=
  EmptyBox.join 29 27533 case15lllrllllrlrlrl case15lllrllllrlrlrr

theorem case15lllrllllrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) 2 21104) :=
  EmptyBox.join 3 8589 case15lllrllllrlrll case15lllrllllrlrlr

theorem case15lllrllllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) 5 6393) :=
  EmptyBox.join 2 21104 case15lllrllllrlrl case15lllrllllrlrr

theorem case15lllrllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) 2 27622) :=
  EmptyBox.join 5 6393 case15lllrllllrll case15lllrllllrlr

theorem case15lllrllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) 4 15653) :=
  EmptyBox.join 2 27622 case15lllrllllrl case15lllrllllrr

theorem case15lllrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 78114) :=
  EmptyBox.join 4 15653 case15lllrlllll case15lllrllllr

theorem case15lllrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) :=
  EmptyBox.join 28 78114 case15lllrllll case15lllrlllr

theorem case15lllrllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) 28 73200) :=
  EmptyBox.join 3 9503 case15lllrllrll case15lllrllrlr

theorem case15lllrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) 29 46729) :=
  EmptyBox.join 28 73200 case15lllrllrl case15lllrllrr

theorem case15lllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) 20 9884) :=
  EmptyBox.join 29 46729 case15lllrlll case15lllrllr

theorem case15lllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) 29 81503) :=
  EmptyBox.join 20 9884 case15lllrll case15lllrlr

theorem case15lllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 4 11023) :=
  EmptyBox.join 29 81503 case15lllrl case15lllrr

theorem case15lll : EmptyBox (config 16 15) (setHi (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) :=
  EmptyBox.join 4 11023 case15llll case15lllr

theorem case15llrlrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 4 4643) 28 94610) :=
  EmptyBox.join 2 24737 case15llrlrlrll case15llrlrlrlr

theorem case15llrlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 4 4643) :=
  EmptyBox.join 28 94610 case15llrlrlrl case15llrlrlrr

theorem case15llrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) :=
  EmptyBox.join 4 4643 case15llrlrll case15llrlrlr

theorem case15llrlrrlllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 2 20375) 5 12985) :=
  EmptyBox.join 3 11524 case15llrlrrllllllll case15llrlrrlllllllr

theorem case15llrlrrllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 2 20375) :=
  EmptyBox.join 5 12985 case15llrlrrlllllll case15llrlrrllllllr

theorem case15llrlrrlllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 2 20375) :=
  EmptyBox.join 3 11524 case15llrlrrlllllrl case15llrlrrlllllrr

theorem case15llrlrrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) :=
  EmptyBox.join 2 20375 case15llrlrrllllll case15llrlrrlllllr

theorem case15llrlrrllllrllrlrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8581) 20 3901) 19 11581) 3 8705) 5 13541) 4 17406) 2 19844) :=
  EmptyBox.join 19 5458 case15llrlrrllllrllrlrlrll case15llrlrrllllrllrlrlrlr

theorem case15llrlrrllllrllrlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8581) 20 3901) 19 11581) 3 8705) 5 13541) 4 17406) :=
  EmptyBox.join 2 19844 case15llrlrrllllrllrlrlrl case15llrlrrllllrllrlrlrr

theorem case15llrlrrllllrllrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8581) 20 3901) 19 11581) 3 8705) 5 13541) :=
  EmptyBox.join 4 17406 case15llrlrrllllrllrlrll case15llrlrrllllrllrlrlr

theorem case15llrlrrllllrllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8581) 20 3901) 19 11581) 3 8705) :=
  EmptyBox.join 5 13541 case15llrlrrllllrllrlrl case15llrlrrllllrllrlrr

theorem case15llrlrrllllrllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8581) 20 3901) 19 11581) :=
  EmptyBox.join 3 8705 case15llrlrrllllrllrll case15llrlrrllllrllrlr

theorem case15llrlrrllllrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8581) 20 3901) :=
  EmptyBox.join 19 11581 case15llrlrrllllrllrl case15llrlrrllllrllrr

theorem case15llrlrrllllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8581) :=
  EmptyBox.join 20 3901 case15llrlrrllllrlll case15llrlrrllllrllr

theorem case15llrlrrllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) :=
  EmptyBox.join 20 8581 case15llrlrrllllrll case15llrlrrllllrlr

theorem case15llrlrrllllrrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8449) 29 28728) 2 21254) 19 6051) :=
  EmptyBox.join 2 18587 case15llrlrrllllrrlllll case15llrlrrllllrrllllr

theorem case15llrlrrllllrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8449) 29 28728) 2 21254) :=
  EmptyBox.join 19 6051 case15llrlrrllllrrllll case15llrlrrllllrrlllr

theorem case15llrlrrllllrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8449) 29 28728) :=
  EmptyBox.join 2 21254 case15llrlrrllllrrlll case15llrlrrllllrrllr

theorem case15llrlrrllllrrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8449) 29 28728) 2 20006) 5 13127) :=
  EmptyBox.join 20 3846 case15llrlrrllllrrlrlll case15llrlrrllllrrlrllr

theorem case15llrlrrllllrrlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8449) 29 28728) 2 20006) 5 13127) :=
  EmptyBox.join 4 17061 case15llrlrrllllrrlrlrl case15llrlrrllllrrlrlrr

theorem case15llrlrrllllrrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8449) 29 28728) 2 20006) :=
  EmptyBox.join 5 13127 case15llrlrrllllrrlrll case15llrlrrllllrrlrlr

theorem case15llrlrrllllrrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8449) 29 28728) :=
  EmptyBox.join 2 20006 case15llrlrrllllrrlrl case15llrlrrllllrrlrr

theorem case15llrlrrllllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) 20 8449) :=
  EmptyBox.join 29 28728 case15llrlrrllllrrll case15llrlrrllllrrlr

theorem case15llrlrrllllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) 3 11524) :=
  EmptyBox.join 20 8449 case15llrlrrllllrrl case15llrlrrllllrrr

theorem case15llrlrrllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 4 15653) :=
  EmptyBox.join 3 11524 case15llrlrrllllrl case15llrlrrllllrr

theorem case15llrlrrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) :=
  EmptyBox.join 4 15653 case15llrlrrlllll case15llrlrrllllr

theorem case15llrlrrlllrrlrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 3 8739) 2 20375) 4 15653) 1 25887) 20 8548) 29 28728) :=
  EmptyBox.join 5 16965 case15llrlrrlllrrlrllrl case15llrlrrlllrrlrllrr

theorem case15llrlrrlllrrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 3 8739) 2 20375) 4 15653) 1 25887) 20 8548) :=
  EmptyBox.join 29 28728 case15llrlrrlllrrlrlll case15llrlrrlllrrlrllr

theorem case15llrlrrlllrrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 3 8739) 2 20375) 4 15653) 1 25887) :=
  EmptyBox.join 20 8548 case15llrlrrlllrrlrll case15llrlrrlllrrlrlr

theorem case15llrlrrlllrrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 3 8739) 2 20375) 4 15653) :=
  EmptyBox.join 1 25887 case15llrlrrlllrrlrl case15llrlrrlllrrlrr

theorem case15llrlrrlllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 3 8739) 2 20375) :=
  EmptyBox.join 4 15653 case15llrlrrlllrrll case15llrlrrlllrrlr

theorem case15llrlrrlllrrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 3 8739) 2 20375) 19 13832) :=
  EmptyBox.join 4 15653 case15llrlrrlllrrrll case15llrlrrlllrrrlr

theorem case15llrlrrlllrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 3 8739) 2 20375) :=
  EmptyBox.join 19 13832 case15llrlrrlllrrrl case15llrlrrlllrrrr

theorem case15llrlrrlllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) 3 8739) :=
  EmptyBox.join 2 20375 case15llrlrrlllrrl case15llrlrrlllrrr

theorem case15llrlrrlllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 5 15364) :=
  EmptyBox.join 3 8739 case15llrlrrlllrl case15llrlrrlllrr

theorem case15llrlrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) :=
  EmptyBox.join 5 15364 case15llrlrrllll case15llrlrrlllr

theorem case15llrlrrllrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 29 82438) 3 11524) 20 8827) :=
  EmptyBox.join 1 25887 case15llrlrrllrlrll case15llrlrrllrlrlr

theorem case15llrlrrllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 29 82438) 3 11524) :=
  EmptyBox.join 20 8827 case15llrlrrllrlrl case15llrlrrllrlrr

theorem case15llrlrrllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) 29 82438) :=
  EmptyBox.join 3 11524 case15llrlrrllrll case15llrlrrllrlr

theorem case15llrlrrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) 29 48790) :=
  EmptyBox.join 29 82438 case15llrlrrllrl case15llrlrrllrr

theorem case15llrlrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) 2 23265) :=
  EmptyBox.join 29 48790 case15llrlrrlll case15llrlrrllr

theorem case15llrlrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) 28 79766) :=
  EmptyBox.join 2 23265 case15llrlrrll case15llrlrrlr

theorem case15llrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) 4 11023) :=
  EmptyBox.join 28 79766 case15llrlrrl case15llrlrrr

theorem case15llrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) 3 4812) :=
  EmptyBox.join 4 11023 case15llrlrl case15llrlrr

theorem case15llrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) 20 12894) :=
  EmptyBox.join 3 4812 case15llrll case15llrlr

theorem case15llr : EmptyBox (config 16 15) (setLo (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) 5 11023) :=
  EmptyBox.join 20 12894 case15llrl case15llrr

theorem case15ll : EmptyBox (config 16 15) (setHi (setHi (seed (config 16 15)) 5 19005) 4 19005) :=
  EmptyBox.join 5 11023 case15lll case15llr

theorem case15lrllllllrlrrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 29 27594) 4 26925) 20 1786) 3 8022) 2 20610) 29 48845) 3 13798) 4 22331) 28 56426) :=
  EmptyBox.join 3 10846 case15lrllllllrlrrllllll case15lrllllllrlrrlllllr

theorem case15lrllllllrlrrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 29 27594) 4 26925) 20 1786) 3 8022) 2 20610) 29 48845) 3 13798) 4 22331) :=
  EmptyBox.join 28 56426 case15lrllllllrlrrlllll case15lrllllllrlrrllllr

theorem case15lrllllllrlrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 29 27594) 4 26925) 20 1786) 3 8022) 2 20610) 29 48845) 3 13798) :=
  EmptyBox.join 4 22331 case15lrllllllrlrrllll case15lrllllllrlrrlllr

theorem case15lrllllllrlrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 29 27594) 4 26925) 20 1786) 3 8022) 2 20610) 29 48845) :=
  EmptyBox.join 3 13798 case15lrllllllrlrrlll case15lrllllllrlrrllr

theorem case15lrllllllrlrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 29 27594) 4 26925) 20 1786) 3 8022) 2 20610) :=
  EmptyBox.join 29 48845 case15lrllllllrlrrll case15lrllllllrlrrlr

theorem case15lrllllllrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 29 27594) 4 26925) 20 1786) 3 8022) :=
  EmptyBox.join 2 20610 case15lrllllllrlrrl case15lrllllllrlrrr

theorem case15lrllllllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 29 27594) 4 26925) 20 1786) :=
  EmptyBox.join 3 8022 case15lrllllllrlrl case15lrllllllrlrr

theorem case15lrllllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 29 27594) 4 26925) :=
  EmptyBox.join 20 1786 case15lrllllllrll case15lrllllllrlr

theorem case15lrllllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 29 27594) :=
  EmptyBox.join 4 26925 case15lrllllllrl case15lrllllllrr

theorem case15lrllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) :=
  EmptyBox.join 29 27594 case15lrlllllll case15lrllllllr

theorem case15lrlllllrlrlrllllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) 3 6881) 29 42346) 2 22706) 3 13327) 4 21640) 1 25887) 28 54877) 5 9049) 2 19169) :=
  EmptyBox.join 3 9934 case15lrlllllrlrlrllllllrll case15lrlllllrlrlrllllllrlr

theorem case15lrlllllrlrlrllllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) 3 6881) 29 42346) 2 22706) 3 13327) 4 21640) 1 25887) 28 54877) 5 9049) :=
  EmptyBox.join 2 19169 case15lrlllllrlrlrllllllrl case15lrlllllrlrlrllllllrr

theorem case15lrlllllrlrlrllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) 3 6881) 29 42346) 2 22706) 3 13327) 4 21640) 1 25887) 28 54877) :=
  EmptyBox.join 5 9049 case15lrlllllrlrlrlllllll case15lrlllllrlrlrllllllr

theorem case15lrlllllrlrlrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) 3 6881) 29 42346) 2 22706) 3 13327) 4 21640) 1 25887) :=
  EmptyBox.join 28 54877 case15lrlllllrlrlrllllll case15lrlllllrlrlrlllllr

theorem case15lrlllllrlrlrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) 3 6881) 29 42346) 2 22706) 3 13327) 4 21640) :=
  EmptyBox.join 1 25887 case15lrlllllrlrlrlllll case15lrlllllrlrlrllllr

theorem case15lrlllllrlrlrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) 3 6881) 29 42346) 2 22706) 3 13327) :=
  EmptyBox.join 4 21640 case15lrlllllrlrlrllll case15lrlllllrlrlrlllr

theorem case15lrlllllrlrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) 3 6881) 29 42346) 2 22706) :=
  EmptyBox.join 3 13327 case15lrlllllrlrlrlll case15lrlllllrlrlrllr

theorem case15lrlllllrlrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) 3 6881) 29 42346) :=
  EmptyBox.join 2 22706 case15lrlllllrlrlrll case15lrlllllrlrlrlr

theorem case15lrlllllrlrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) 3 6881) 29 42346) :=
  EmptyBox.join 1 25887 case15lrlllllrlrlrrl case15lrlllllrlrlrrr

theorem case15lrlllllrlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) 3 6881) :=
  EmptyBox.join 29 42346 case15lrlllllrlrlrl case15lrlllllrlrlrr

theorem case15lrlllllrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) :=
  EmptyBox.join 3 6881 case15lrlllllrlrll case15lrlllllrlrlr

theorem case15lrlllllrlrrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) 29 26575) 2 20818) :=
  EmptyBox.join 3 6881 case15lrlllllrlrrrll case15lrlllllrlrrrlr

theorem case15lrlllllrlrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) 29 26575) :=
  EmptyBox.join 2 20818 case15lrlllllrlrrrl case15lrlllllrlrrrr

theorem case15lrlllllrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) 4 23635) :=
  EmptyBox.join 29 26575 case15lrlllllrlrrl case15lrlllllrlrrr

theorem case15lrlllllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) 5 6393) :=
  EmptyBox.join 4 23635 case15lrlllllrlrl case15lrlllllrlrr

theorem case15lrlllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) 4 26988) :=
  EmptyBox.join 5 6393 case15lrlllllrll case15lrlllllrlr

theorem case15lrlllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 20 4671) :=
  EmptyBox.join 4 26988 case15lrlllllrl case15lrlllllrr

theorem case15lrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) :=
  EmptyBox.join 20 4671 case15lrllllll case15lrlllllr

theorem case15lrllllrllllrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 5 13708) 2 18918) :=
  EmptyBox.join 3 10052 case15lrllllrllllrllllll case15lrllllrllllrlllllr

theorem case15lrllllrllllrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 5 13708) :=
  EmptyBox.join 2 18918 case15lrllllrllllrlllll case15lrllllrllllrllllr

theorem case15lrllllrllllrlllrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 5 13708) 2 18918) 19 8038) 3 10932) :=
  EmptyBox.join 4 19903 case15lrllllrllllrlllrllrl case15lrllllrllllrlllrllrr

theorem case15lrllllrllllrlllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 5 13708) 2 18918) 19 8038) :=
  EmptyBox.join 3 10932 case15lrllllrllllrlllrlll case15lrllllrllllrlllrllr

theorem case15lrllllrllllrlllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 5 13708) 2 18918) :=
  EmptyBox.join 19 8038 case15lrllllrllllrlllrll case15lrllllrllllrlllrlr

theorem case15lrllllrllllrlllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 5 13708) :=
  EmptyBox.join 2 18918 case15lrllllrllllrlllrl case15lrllllrllllrlllrr

theorem case15lrllllrllllrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) :=
  EmptyBox.join 5 13708 case15lrllllrllllrllll case15lrllllrllllrlllr

theorem case15lrllllrllllrllrllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 1 27432) 5 13708) 20 3514) 29 15932) 2 20390) :=
  EmptyBox.join 1 22792 case15lrllllrllllrllrllrrll case15lrllllrllllrllrllrrlr

theorem case15lrllllrllllrllrllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 1 27432) 5 13708) 20 3514) 29 15932) :=
  EmptyBox.join 2 20390 case15lrllllrllllrllrllrrl case15lrllllrllllrllrllrrr

theorem case15lrllllrllllrllrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 1 27432) 5 13708) 20 3514) :=
  EmptyBox.join 29 15932 case15lrllllrllllrllrllrl case15lrllllrllllrllrllrr

theorem case15lrllllrllllrllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 1 27432) 5 13708) :=
  EmptyBox.join 20 3514 case15lrllllrllllrllrlll case15lrllllrllllrllrllr

theorem case15lrllllrllllrllrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 1 27432) 5 13708) 2 18918) :=
  EmptyBox.join 3 10593 case15lrllllrllllrllrlrll case15lrllllrllllrllrlrlr

theorem case15lrllllrllllrllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 1 27432) 5 13708) :=
  EmptyBox.join 2 18918 case15lrllllrllllrllrlrl case15lrllllrllllrllrlrr

theorem case15lrllllrllllrllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) 1 27432) :=
  EmptyBox.join 5 13708 case15lrllllrllllrllrll case15lrllllrllllrllrlr

theorem case15lrllllrllllrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) 4 21144) :=
  EmptyBox.join 1 27432 case15lrllllrllllrllrl case15lrllllrllllrllrr

theorem case15lrllllrllllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 22417) :=
  EmptyBox.join 4 21144 case15lrllllrllllrlll case15lrllllrllllrllr

theorem case15lrllllrllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) :=
  EmptyBox.join 2 22417 case15lrllllrllllrll case15lrllllrllllrlr

theorem case15lrllllrllllrrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 20421) 4 21664) 3 8684) :=
  EmptyBox.join 2 18471 case15lrllllrllllrrllrl case15lrllllrllllrrllrr

theorem case15lrllllrllllrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 20421) 4 21664) :=
  EmptyBox.join 3 8684 case15lrllllrllllrrlll case15lrllllrllllrrllr

theorem case15lrllllrllllrrlrlrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 20421) 4 21664) 19 8038) 3 11320) 1 26691) 2 18354) 5 17067) :=
  EmptyBox.join 3 13447 case15lrllllrllllrrlrlrllrl case15lrllllrllllrrlrlrllrr

theorem case15lrllllrllllrrlrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 20421) 4 21664) 19 8038) 3 11320) 1 26691) 2 18354) :=
  EmptyBox.join 5 17067 case15lrllllrllllrrlrlrlll case15lrllllrllllrrlrlrllr

theorem case15lrllllrllllrrlrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 20421) 4 21664) 19 8038) 3 11320) 1 26691) :=
  EmptyBox.join 2 18354 case15lrllllrllllrrlrlrll case15lrllllrllllrrlrlrlr

theorem case15lrllllrllllrrlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 20421) 4 21664) 19 8038) 3 11320) :=
  EmptyBox.join 1 26691 case15lrllllrllllrrlrlrl case15lrllllrllllrrlrlrr

theorem case15lrllllrllllrrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 20421) 4 21664) 19 8038) :=
  EmptyBox.join 3 11320 case15lrllllrllllrrlrll case15lrllllrllllrrlrlr

theorem case15lrllllrllllrrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 20421) 4 21664) :=
  EmptyBox.join 19 8038 case15lrllllrllllrrlrl case15lrllllrllllrrlrr

theorem case15lrllllrllllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) 2 20421) :=
  EmptyBox.join 4 21664 case15lrllllrllllrrll case15lrllllrllllrrlr

theorem case15lrllllrllllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) 5 15653) :=
  EmptyBox.join 2 20421 case15lrllllrllllrrl case15lrllllrllllrrr

theorem case15lrllllrllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 3 4881) :=
  EmptyBox.join 5 15653 case15lrllllrllllrl case15lrllllrllllrr

theorem case15lrllllrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) :=
  EmptyBox.join 3 4881 case15lrllllrlllll case15lrllllrllllr

theorem case15lrllllrlllrllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 2 20854) 5 15653) 29 16941) 20 3755) :=
  EmptyBox.join 3 8434 case15lrllllrlllrllrrl case15lrllllrlllrllrrr

theorem case15lrllllrlllrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 2 20854) 5 15653) 29 16941) :=
  EmptyBox.join 20 3755 case15lrllllrlllrllrl case15lrllllrlllrllrr

theorem case15lrllllrlllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 2 20854) 5 15653) :=
  EmptyBox.join 29 16941 case15lrllllrlllrlll case15lrllllrlllrllr

theorem case15lrllllrlllrlrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 2 20854) 5 15653) 3 7534) 1 25676) 4 24983) :=
  EmptyBox.join 2 18261 case15lrllllrlllrlrrlll case15lrllllrlllrlrrllr

theorem case15lrllllrlllrlrrlrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 2 20854) 5 15653) 3 7534) 1 25676) 4 24983) 20 2916) 29 12918) :=
  EmptyBox.join 5 17597 case15lrllllrlllrlrrlrrrl case15lrllllrlllrlrrlrrrr

theorem case15lrllllrlllrlrrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 2 20854) 5 15653) 3 7534) 1 25676) 4 24983) 20 2916) :=
  EmptyBox.join 29 12918 case15lrllllrlllrlrrlrrl case15lrllllrlllrlrrlrrr

theorem case15lrllllrlllrlrrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 2 20854) 5 15653) 3 7534) 1 25676) 4 24983) :=
  EmptyBox.join 20 2916 case15lrllllrlllrlrrlrl case15lrllllrlllrlrrlrr

theorem case15lrllllrlllrlrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 2 20854) 5 15653) 3 7534) 1 25676) :=
  EmptyBox.join 4 24983 case15lrllllrlllrlrrll case15lrllllrlllrlrrlr

theorem case15lrllllrlllrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 2 20854) 5 15653) 3 7534) :=
  EmptyBox.join 1 25676 case15lrllllrlllrlrrl case15lrllllrlllrlrrr

theorem case15lrllllrlllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 2 20854) 5 15653) :=
  EmptyBox.join 3 7534 case15lrllllrlllrlrl case15lrllllrlllrlrr

theorem case15lrllllrlllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) 2 20854) :=
  EmptyBox.join 5 15653 case15lrllllrlllrll case15lrllllrlllrlr

theorem case15lrllllrlllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) 4 23589) :=
  EmptyBox.join 2 20854 case15lrllllrlllrl case15lrllllrlllrr

theorem case15lrllllrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 28 68292) :=
  EmptyBox.join 4 23589 case15lrllllrllll case15lrllllrlllr

theorem case15lrllllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) :=
  EmptyBox.join 28 68292 case15lrllllrlll case15lrllllrllr

theorem case15lrllllrlrlrlllllllrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) 19 11843) 3 8130) 29 42437) 5 13149) 20 2724) :=
  EmptyBox.join 4 20384 case15lrllllrlrlrlllllllrllrl case15lrllllrlrlrlllllllrllrr

theorem case15lrllllrlrlrlllllllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) 19 11843) 3 8130) 29 42437) 5 13149) :=
  EmptyBox.join 20 2724 case15lrllllrlrlrlllllllrlll case15lrllllrlrlrlllllllrllr

theorem case15lrllllrlrlrlllllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) 19 11843) 3 8130) 29 42437) :=
  EmptyBox.join 5 13149 case15lrllllrlrlrlllllllrll case15lrllllrlrlrlllllllrlr

theorem case15lrllllrlrlrlllllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) 19 11843) 3 8130) :=
  EmptyBox.join 29 42437 case15lrllllrlrlrlllllllrl case15lrllllrlrlrlllllllrr

theorem case15lrllllrlrlrlllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) 19 11843) :=
  EmptyBox.join 3 8130 case15lrllllrlrlrllllllll case15lrllllrlrlrlllllllr

theorem case15lrllllrlrlrllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) :=
  EmptyBox.join 19 11843 case15lrllllrlrlrlllllll case15lrllllrlrlrllllllr

theorem case15lrllllrlrlrlllllrrlllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) 20 2688) 19 12414) 5 13523) 1 26730) 3 8130) 20 5094) :=
  EmptyBox.join 1 22385 case15lrllllrlrlrlllllrrlllrrl case15lrllllrlrlrlllllrrlllrrr

theorem case15lrllllrlrlrlllllrrlllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) 20 2688) 19 12414) 5 13523) 1 26730) 3 8130) :=
  EmptyBox.join 20 5094 case15lrllllrlrlrlllllrrlllrl case15lrllllrlrlrlllllrrlllrr

theorem case15lrllllrlrlrlllllrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) 20 2688) 19 12414) 5 13523) 1 26730) :=
  EmptyBox.join 3 8130 case15lrllllrlrlrlllllrrllll case15lrllllrlrlrlllllrrlllr

theorem case15lrllllrlrlrlllllrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) 20 2688) 19 12414) 5 13523) :=
  EmptyBox.join 1 26730 case15lrllllrlrlrlllllrrlll case15lrllllrlrlrlllllrrllr

theorem case15lrllllrlrlrlllllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) 20 2688) 19 12414) :=
  EmptyBox.join 5 13523 case15lrllllrlrlrlllllrrll case15lrllllrlrlrlllllrrlr

theorem case15lrllllrlrlrlllllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) 20 2688) :=
  EmptyBox.join 19 12414 case15lrllllrlrlrlllllrrl case15lrllllrlrlrlllllrrr

theorem case15lrllllrlrlrlllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 4 21664) :=
  EmptyBox.join 20 2688 case15lrllllrlrlrlllllrl case15lrllllrlrlrlllllrr

theorem case15lrllllrlrlrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) :=
  EmptyBox.join 4 21664 case15lrllllrlrlrllllll case15lrllllrlrlrlllllr

theorem case15lrllllrlrlrllllrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 20 4043) 1 25887) 4 20930) :=
  EmptyBox.join 5 13398 case15lrllllrlrlrllllrrlll case15lrllllrlrlrllllrrllr

theorem case15lrllllrlrlrllllrrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 20 4043) 1 25887) 4 20930) 3 14612) :=
  EmptyBox.join 5 13430 case15lrllllrlrlrllllrrlrll case15lrllllrlrlrllllrrlrlr

theorem case15lrllllrlrlrllllrrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 20 4043) 1 25887) 4 20930) :=
  EmptyBox.join 3 14612 case15lrllllrlrlrllllrrlrl case15lrllllrlrlrllllrrlrr

theorem case15lrllllrlrlrllllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 20 4043) 1 25887) :=
  EmptyBox.join 4 20930 case15lrllllrlrlrllllrrll case15lrllllrlrlrllllrrlr

theorem case15lrllllrlrlrllllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) 20 4043) :=
  EmptyBox.join 1 25887 case15lrllllrlrlrllllrrl case15lrllllrlrlrllllrrr

theorem case15lrllllrlrlrllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) 3 10483) :=
  EmptyBox.join 20 4043 case15lrllllrlrlrllllrl case15lrllllrlrlrllllrr

theorem case15lrllllrlrlrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) 2 20421) :=
  EmptyBox.join 3 10483 case15lrllllrlrlrlllll case15lrllllrlrlrllllr

theorem case15lrllllrlrlrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 52587) :=
  EmptyBox.join 2 20421 case15lrllllrlrlrllll case15lrllllrlrlrlllr

theorem case15lrllllrlrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) :=
  EmptyBox.join 29 52587 case15lrllllrlrlrlll case15lrllllrlrlrllr

theorem case15lrllllrlrlrlrllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 53065) 2 20421) 3 11553) 20 3651) 3 13582) :=
  EmptyBox.join 4 21664 case15lrllllrlrlrlrllrrll case15lrllllrlrlrlrllrrlr

theorem case15lrllllrlrlrlrllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 53065) 2 20421) 3 11553) 20 3651) :=
  EmptyBox.join 3 13582 case15lrllllrlrlrlrllrrl case15lrllllrlrlrlrllrrr

theorem case15lrllllrlrlrlrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 53065) 2 20421) 3 11553) :=
  EmptyBox.join 20 3651 case15lrllllrlrlrlrllrl case15lrllllrlrlrlrllrr

theorem case15lrllllrlrlrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 53065) 2 20421) :=
  EmptyBox.join 3 11553 case15lrllllrlrlrlrlll case15lrllllrlrlrlrllr

theorem case15lrllllrlrlrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) 29 53065) :=
  EmptyBox.join 2 20421 case15lrllllrlrlrlrll case15lrllllrlrlrlrlr

theorem case15lrllllrlrlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) 5 15634) :=
  EmptyBox.join 29 53065 case15lrllllrlrlrlrl case15lrllllrlrlrlrr

theorem case15lrllllrlrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) 28 61855) :=
  EmptyBox.join 5 15634 case15lrllllrlrlrll case15lrllllrlrlrlr

theorem case15lrllllrlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 3 4881) :=
  EmptyBox.join 28 61855 case15lrllllrlrlrl case15lrllllrlrlrr

theorem case15lrllllrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) :=
  EmptyBox.join 3 4881 case15lrllllrlrll case15lrllllrlrlr

theorem case15lrllllrlrrllrrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 20 3545) 3 8328) 1 25291) 29 52587) 2 20822) 5 13392) 3 12691) :=
  EmptyBox.join 4 25077 case15lrllllrlrrllrrllllll case15lrllllrlrrllrrlllllr

theorem case15lrllllrlrrllrrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 20 3545) 3 8328) 1 25291) 29 52587) 2 20822) 5 13392) :=
  EmptyBox.join 3 12691 case15lrllllrlrrllrrlllll case15lrllllrlrrllrrllllr

theorem case15lrllllrlrrllrrlllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 20 3545) 3 8328) 1 25291) 29 52587) 2 20822) 5 13392) 3 13745) :=
  EmptyBox.join 4 25076 case15lrllllrlrrllrrlllrll case15lrllllrlrrllrrlllrlr

theorem case15lrllllrlrrllrrlllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 20 3545) 3 8328) 1 25291) 29 52587) 2 20822) 5 13392) :=
  EmptyBox.join 3 13745 case15lrllllrlrrllrrlllrl case15lrllllrlrrllrrlllrr

theorem case15lrllllrlrrllrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 20 3545) 3 8328) 1 25291) 29 52587) 2 20822) :=
  EmptyBox.join 5 13392 case15lrllllrlrrllrrllll case15lrllllrlrrllrrlllr

theorem case15lrllllrlrrllrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 20 3545) 3 8328) 1 25291) 29 52587) :=
  EmptyBox.join 2 20822 case15lrllllrlrrllrrlll case15lrllllrlrrllrrllr

theorem case15lrllllrlrrllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 20 3545) 3 8328) 1 25291) :=
  EmptyBox.join 29 52587 case15lrllllrlrrllrrll case15lrllllrlrrllrrlr

theorem case15lrllllrlrrllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 20 3545) 3 8328) :=
  EmptyBox.join 1 25291 case15lrllllrlrrllrrl case15lrllllrlrrllrrr

theorem case15lrllllrlrrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 20 3545) :=
  EmptyBox.join 3 8328 case15lrllllrlrrllrl case15lrllllrlrrllrr

theorem case15lrllllrlrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) :=
  EmptyBox.join 20 3545 case15lrllllrlrrlll case15lrllllrlrrllr

theorem case15lrllllrlrrlrrllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 3 7504) 29 52587) 1 25676) 29 43959) 2 21295) 19 10378) 2 18550) :=
  EmptyBox.join 1 21773 case15lrllllrlrrlrrlllllll case15lrllllrlrrlrrllllllr

theorem case15lrllllrlrrlrrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 3 7504) 29 52587) 1 25676) 29 43959) 2 21295) 19 10378) :=
  EmptyBox.join 2 18550 case15lrllllrlrrlrrllllll case15lrllllrlrrlrrlllllr

theorem case15lrllllrlrrlrrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 3 7504) 29 52587) 1 25676) 29 43959) 2 21295) :=
  EmptyBox.join 19 10378 case15lrllllrlrrlrrlllll case15lrllllrlrrlrrllllr

theorem case15lrllllrlrrlrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 3 7504) 29 52587) 1 25676) 29 43959) :=
  EmptyBox.join 2 21295 case15lrllllrlrrlrrllll case15lrllllrlrrlrrlllr

theorem case15lrllllrlrrlrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 3 7504) 29 52587) 1 25676) :=
  EmptyBox.join 29 43959 case15lrllllrlrrlrrlll case15lrllllrlrrlrrllr

theorem case15lrllllrlrrlrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 3 7504) 29 52587) :=
  EmptyBox.join 1 25676 case15lrllllrlrrlrrll case15lrllllrlrrlrrlr

theorem case15lrllllrlrrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) 3 7504) :=
  EmptyBox.join 29 52587 case15lrllllrlrrlrrl case15lrllllrlrrlrrr

theorem case15lrllllrlrrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) 5 15604) :=
  EmptyBox.join 3 7504 case15lrllllrlrrlrl case15lrllllrlrrlrr

theorem case15lrllllrlrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) 28 53097) :=
  EmptyBox.join 5 15604 case15lrllllrlrrll case15lrllllrlrrlr

theorem case15lrllllrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) 4 23589) :=
  EmptyBox.join 28 53097 case15lrllllrlrrl case15lrllllrlrrr

theorem case15lrllllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 34046) :=
  EmptyBox.join 4 23589 case15lrllllrlrl case15lrllllrlrr

theorem case15lrllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) :=
  EmptyBox.join 29 34046 case15lrllllrll case15lrllllrlr

theorem case15lrllllrrlrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 37837) 29 16850) 20 3365) 5 15653) :=
  EmptyBox.join 1 22879 case15lrllllrrlrrll case15lrllllrrlrrlr

theorem case15lrllllrrlrrrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 37837) 29 16850) 20 3365) 5 15653) 3 6622) 28 49922) 2 19805) :=
  EmptyBox.join 4 29370 case15lrllllrrlrrrrlll case15lrllllrrlrrrrllr

theorem case15lrllllrrlrrrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 37837) 29 16850) 20 3365) 5 15653) 3 6622) 28 49922) :=
  EmptyBox.join 2 19805 case15lrllllrrlrrrrll case15lrllllrrlrrrrlr

theorem case15lrllllrrlrrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 37837) 29 16850) 20 3365) 5 15653) 3 6622) :=
  EmptyBox.join 28 49922 case15lrllllrrlrrrrl case15lrllllrrlrrrrr

theorem case15lrllllrrlrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 37837) 29 16850) 20 3365) 5 15653) :=
  EmptyBox.join 3 6622 case15lrllllrrlrrrl case15lrllllrrlrrrr

theorem case15lrllllrrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 37837) 29 16850) 20 3365) :=
  EmptyBox.join 5 15653 case15lrllllrrlrrl case15lrllllrrlrrr

theorem case15lrllllrrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 37837) 29 16850) :=
  EmptyBox.join 20 3365 case15lrllllrrlrl case15lrllllrrlrr

theorem case15lrllllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 37837) :=
  EmptyBox.join 29 16850 case15lrllllrrll case15lrllllrrlr

theorem case15lrllllrrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 37837) 1 23335) :=
  EmptyBox.join 5 15274 case15lrllllrrrll case15lrllllrrrlr

theorem case15lrllllrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) 29 37837) :=
  EmptyBox.join 1 23335 case15lrllllrrrl case15lrllllrrrr

theorem case15lrllllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) 4 26909) :=
  EmptyBox.join 29 37837 case15lrllllrrl case15lrllllrrr

theorem case15lrllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) 5 11023) :=
  EmptyBox.join 4 26909 case15lrllllrl case15lrllllrr

theorem case15lrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 2 25995) :=
  EmptyBox.join 5 11023 case15lrlllll case15lrllllr

theorem case15lrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) :=
  EmptyBox.join 2 25995 case15lrllll case15lrlllr

theorem case15lrllrlllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 2 27578) 4 26678) 5 6393) :=
  EmptyBox.join 4 23455 case15lrllrlllrl case15lrllrlllrr

theorem case15lrllrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 2 27578) 4 26678) :=
  EmptyBox.join 5 6393 case15lrllrllll case15lrllrlllr

theorem case15lrllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 2 27578) :=
  EmptyBox.join 4 26678 case15lrllrlll case15lrllrllr

theorem case15lrllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) :=
  EmptyBox.join 2 27578 case15lrllrll case15lrllrlr

theorem case15lrllrrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 4 26988) 28 61150) 5 15653) 2 27791) :=
  EmptyBox.join 4 23635 case15lrllrrlllll case15lrllrrllllr

theorem case15lrllrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 4 26988) 28 61150) 5 15653) :=
  EmptyBox.join 2 27791 case15lrllrrllll case15lrllrrlllr

theorem case15lrllrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 4 26988) 28 61150) :=
  EmptyBox.join 5 15653 case15lrllrrlll case15lrllrrllr

theorem case15lrllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 4 26988) :=
  EmptyBox.join 28 61150 case15lrllrrll case15lrllrrlr

theorem case15lrllrrrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 4 26988) 2 23284) 5 15653) 20 14007) 4 30276) :=
  EmptyBox.join 3 9503 case15lrllrrrlllll case15lrllrrrllllr

theorem case15lrllrrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 4 26988) 2 23284) 5 15653) 20 14007) :=
  EmptyBox.join 4 30276 case15lrllrrrllll case15lrllrrrlllr

theorem case15lrllrrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 4 26988) 2 23284) 5 15653) :=
  EmptyBox.join 20 14007 case15lrllrrrlll case15lrllrrrllr

theorem case15lrllrrrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 4 26988) 2 23284) 5 15653) :=
  EmptyBox.join 4 30340 case15lrllrrrlrl case15lrllrrrlrr

theorem case15lrllrrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 4 26988) 2 23284) :=
  EmptyBox.join 5 15653 case15lrllrrrll case15lrllrrrlr

theorem case15lrllrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) 4 26988) :=
  EmptyBox.join 2 23284 case15lrllrrrl case15lrllrrrr

theorem case15lrllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) 5 11023) :=
  EmptyBox.join 4 26988 case15lrllrrl case15lrllrrr

theorem case15lrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) 20 7734) :=
  EmptyBox.join 5 11023 case15lrllrl case15lrllrr

theorem case15lrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) 29 78191) :=
  EmptyBox.join 20 7734 case15lrlll case15lrllr

theorem case15lrl : EmptyBox (config 16 15) (setHi (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) 20 17707) :=
  EmptyBox.join 29 78191 case15lrll case15lrlr

theorem case15lr : EmptyBox (config 16 15) (setLo (setHi (seed (config 16 15)) 5 19005) 4 19005) :=
  EmptyBox.join 20 17707 case15lrl case15lrr

theorem case15l : EmptyBox (config 16 15) (setHi (seed (config 16 15)) 5 19005) :=
  EmptyBox.join 4 19005 case15ll case15lr

theorem case15rlllrrlllllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 20 16543) 4 6833) 3 8930) 29 48790) 2 25068) 28 85622) 5 25433) 2 21421) 4 10976) 5 21705) 20 9781) :=
  EmptyBox.join 2 19305 case15rlllrrlllllrlll case15rlllrrlllllrllr

theorem case15rlllrrlllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 20 16543) 4 6833) 3 8930) 29 48790) 2 25068) 28 85622) 5 25433) 2 21421) 4 10976) 5 21705) :=
  EmptyBox.join 20 9781 case15rlllrrlllllrll case15rlllrrlllllrlr

theorem case15rlllrrlllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 20 16543) 4 6833) 3 8930) 29 48790) 2 25068) 28 85622) 5 25433) 2 21421) 4 10976) :=
  EmptyBox.join 5 21705 case15rlllrrlllllrl case15rlllrrlllllrr

theorem case15rlllrrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 20 16543) 4 6833) 3 8930) 29 48790) 2 25068) 28 85622) 5 25433) 2 21421) :=
  EmptyBox.join 4 10976 case15rlllrrllllll case15rlllrrlllllr

theorem case15rlllrrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 20 16543) 4 6833) 3 8930) 29 48790) 2 25068) 28 85622) 5 25433) :=
  EmptyBox.join 2 21421 case15rlllrrlllll case15rlllrrllllr

theorem case15rlllrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 20 16543) 4 6833) 3 8930) 29 48790) 2 25068) 28 85622) :=
  EmptyBox.join 5 25433 case15rlllrrllll case15rlllrrlllr

theorem case15rlllrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 20 16543) 4 6833) 3 8930) 29 48790) 2 25068) :=
  EmptyBox.join 28 85622 case15rlllrrlll case15rlllrrllr

theorem case15rlllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 20 16543) 4 6833) 3 8930) 29 48790) :=
  EmptyBox.join 2 25068 case15rlllrrll case15rlllrrlr

theorem case15rlllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 20 16543) 4 6833) 3 8930) :=
  EmptyBox.join 29 48790 case15rlllrrl case15rlllrrr

theorem case15rlllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 20 16543) 4 6833) :=
  EmptyBox.join 3 8930 case15rlllrl case15rlllrr

theorem case15rlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 20 16543) :=
  EmptyBox.join 4 6833 case15rllll case15rlllr

theorem case15rll : EmptyBox (config 16 15) (setHi (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) :=
  EmptyBox.join 20 16543 case15rlll case15rllr

theorem case15rlrllrlllllllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 4 23635) 3 9417) 2 19022) 19 9846) :=
  EmptyBox.join 4 21690 case15rlrllrlllllllrlll case15rlrllrlllllllrllr

theorem case15rlrllrlllllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 4 23635) 3 9417) 2 19022) :=
  EmptyBox.join 19 9846 case15rlrllrlllllllrll case15rlrllrlllllllrlr

theorem case15rlrllrlllllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 4 23635) 3 9417) :=
  EmptyBox.join 2 19022 case15rlrllrlllllllrl case15rlrllrlllllllrr

theorem case15rlrllrlllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 4 23635) :=
  EmptyBox.join 3 9417 case15rlrllrllllllll case15rlrllrlllllllr

theorem case15rlrllrllllllrrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 4 23635) 3 11887) 20 11640) 2 18769) 1 26025) 5 20596) 19 9139) :=
  EmptyBox.join 4 25043 case15rlrllrllllllrrllllll case15rlrllrllllllrrlllllr

theorem case15rlrllrllllllrrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 4 23635) 3 11887) 20 11640) 2 18769) 1 26025) 5 20596) :=
  EmptyBox.join 19 9139 case15rlrllrllllllrrlllll case15rlrllrllllllrrllllr

theorem case15rlrllrllllllrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 4 23635) 3 11887) 20 11640) 2 18769) 1 26025) :=
  EmptyBox.join 5 20596 case15rlrllrllllllrrllll case15rlrllrllllllrrlllr

theorem case15rlrllrllllllrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 4 23635) 3 11887) 20 11640) 2 18769) :=
  EmptyBox.join 1 26025 case15rlrllrllllllrrlll case15rlrllrllllllrrllr

theorem case15rlrllrllllllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 4 23635) 3 11887) 20 11640) :=
  EmptyBox.join 2 18769 case15rlrllrllllllrrll case15rlrllrllllllrrlr

theorem case15rlrllrllllllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 4 23635) 3 11887) :=
  EmptyBox.join 20 11640 case15rlrllrllllllrrl case15rlrllrllllllrrr

theorem case15rlrllrllllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 4 23635) :=
  EmptyBox.join 3 11887 case15rlrllrllllllrl case15rlrllrllllllrr

theorem case15rlrllrllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) :=
  EmptyBox.join 4 23635 case15rlrllrlllllll case15rlrllrllllllr

theorem case15rlrllrlllllrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 3 9569) 4 23635) 20 11670) :=
  EmptyBox.join 2 19136 case15rlrllrlllllrrlll case15rlrllrlllllrrllr

theorem case15rlrllrlllllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 3 9569) 4 23635) :=
  EmptyBox.join 20 11670 case15rlrllrlllllrrll case15rlrllrlllllrrlr

theorem case15rlrllrlllllrrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 3 9569) 4 23635) 2 19002) 19 12260) 20 11890) :=
  EmptyBox.join 5 24555 case15rlrllrlllllrrrllll case15rlrllrlllllrrrlllr

theorem case15rlrllrlllllrrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 3 9569) 4 23635) 2 19002) 19 12260) :=
  EmptyBox.join 20 11890 case15rlrllrlllllrrrlll case15rlrllrlllllrrrllr

theorem case15rlrllrlllllrrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 3 9569) 4 23635) 2 19002) :=
  EmptyBox.join 19 12260 case15rlrllrlllllrrrll case15rlrllrlllllrrrlr

theorem case15rlrllrlllllrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 3 9569) 4 23635) :=
  EmptyBox.join 2 19002 case15rlrllrlllllrrrl case15rlrllrlllllrrrr

theorem case15rlrllrlllllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) 3 9569) :=
  EmptyBox.join 4 23635 case15rlrllrlllllrrl case15rlrllrlllllrrr

theorem case15rlrllrlllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) 5 22793) :=
  EmptyBox.join 3 9569 case15rlrllrlllllrl case15rlrllrlllllrr

theorem case15rlrllrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) 2 21129) :=
  EmptyBox.join 5 22793 case15rlrllrllllll case15rlrllrlllllr

theorem case15rlrllrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 27682) :=
  EmptyBox.join 2 21129 case15rlrllrlllll case15rlrllrllllr

theorem case15rlrllrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) :=
  EmptyBox.join 2 27682 case15rlrllrllll case15rlrllrlllr

theorem case15rlrllrllrlrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 23265) 3 10789) 2 20237) 19 14708) 5 29416) 20 13314) :=
  EmptyBox.join 4 23635 case15rlrllrllrlrlllll case15rlrllrllrlrllllr

theorem case15rlrllrllrlrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 23265) 3 10789) 2 20237) 19 14708) 5 29416) :=
  EmptyBox.join 20 13314 case15rlrllrllrlrllll case15rlrllrllrlrlllr

theorem case15rlrllrllrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 23265) 3 10789) 2 20237) 19 14708) :=
  EmptyBox.join 5 29416 case15rlrllrllrlrlll case15rlrllrllrlrllr

theorem case15rlrllrllrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 23265) 3 10789) 2 20237) :=
  EmptyBox.join 19 14708 case15rlrllrllrlrll case15rlrllrllrlrlr

theorem case15rlrllrllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 23265) 3 10789) :=
  EmptyBox.join 2 20237 case15rlrllrllrlrl case15rlrllrllrlrr

theorem case15rlrllrllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) 2 23265) :=
  EmptyBox.join 3 10789 case15rlrllrllrll case15rlrllrllrlr

theorem case15rlrllrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 5 26988) :=
  EmptyBox.join 2 23265 case15rlrllrllrl case15rlrllrllrr

theorem case15rlrllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) :=
  EmptyBox.join 5 26988 case15rlrllrlll case15rlrllrllr

theorem case15rlrllrlrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 5 23635) 20 15886) 20 7238) :=
  EmptyBox.join 4 29416 case15rlrllrlrllllll case15rlrllrlrlllllr

theorem case15rlrllrlrllllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 5 23635) 20 15886) 20 7238) 28 49737) 2 21681) :=
  EmptyBox.join 4 30009 case15rlrllrlrllllrlll case15rlrllrlrllllrllr

theorem case15rlrllrlrllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 5 23635) 20 15886) 20 7238) 28 49737) :=
  EmptyBox.join 2 21681 case15rlrllrlrllllrll case15rlrllrlrllllrlr

theorem case15rlrllrlrllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 5 23635) 20 15886) 20 7238) :=
  EmptyBox.join 28 49737 case15rlrllrlrllllrl case15rlrllrlrllllrr

theorem case15rlrllrlrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 5 23635) 20 15886) :=
  EmptyBox.join 20 7238 case15rlrllrlrlllll case15rlrllrlrllllr

theorem case15rlrllrlrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 5 23635) :=
  EmptyBox.join 20 15886 case15rlrllrlrllll case15rlrllrlrlllr

theorem case15rlrllrlrllrlllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 5 23635) 20 16294) 4 30340) 2 19914) 3 9262) :=
  EmptyBox.join 5 25194 case15rlrllrlrllrlllrl case15rlrllrlrllrlllrr

theorem case15rlrllrlrllrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 5 23635) 20 16294) 4 30340) 2 19914) :=
  EmptyBox.join 3 9262 case15rlrllrlrllrllll case15rlrllrlrllrlllr

theorem case15rlrllrlrllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 5 23635) 20 16294) 4 30340) :=
  EmptyBox.join 2 19914 case15rlrllrlrllrlll case15rlrllrlrllrllr

theorem case15rlrllrlrllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 5 23635) 20 16294) :=
  EmptyBox.join 4 30340 case15rlrllrlrllrll case15rlrllrlrllrlr

theorem case15rlrllrlrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 5 23635) :=
  EmptyBox.join 20 16294 case15rlrllrlrllrl case15rlrllrlrllrr

theorem case15rlrllrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) :=
  EmptyBox.join 5 23635 case15rlrllrlrlll case15rlrllrlrllr

theorem case15rlrllrlrlrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 2 19914) 3 9643) 5 29458) 20 15476) :=
  EmptyBox.join 4 30340 case15rlrllrlrlrlrlll case15rlrllrlrlrlrllr

theorem case15rlrllrlrlrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 2 19914) 3 9643) 5 29458) :=
  EmptyBox.join 20 15476 case15rlrllrlrlrlrll case15rlrllrlrlrlrlr

theorem case15rlrllrlrlrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 2 19914) 3 9643) 5 29458) :=
  EmptyBox.join 4 30340 case15rlrllrlrlrlrrl case15rlrllrlrlrlrrr

theorem case15rlrllrlrlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 2 19914) 3 9643) :=
  EmptyBox.join 5 29458 case15rlrllrlrlrlrl case15rlrllrlrlrlrr

theorem case15rlrllrlrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) 2 19914) :=
  EmptyBox.join 3 9643 case15rlrllrlrlrll case15rlrllrlrlrlr

theorem case15rlrllrlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) 5 26988) :=
  EmptyBox.join 2 19914 case15rlrllrlrlrl case15rlrllrlrlrr

theorem case15rlrllrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) 2 24789) :=
  EmptyBox.join 5 26988 case15rlrllrlrll case15rlrllrlrlr

theorem case15rlrllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) 4 26988) :=
  EmptyBox.join 2 24789 case15rlrllrlrl case15rlrllrlrr

theorem case15rlrllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) 28 71385) :=
  EmptyBox.join 4 26988 case15rlrllrll case15rlrllrlr

theorem case15rlrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5717) :=
  EmptyBox.join 28 71385 case15rlrllrl case15rlrllrr

theorem case15rlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) :=
  EmptyBox.join 3 5717 case15rlrlll case15rlrllr

theorem case15rlrlrrllllllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) 19 15906) 4 23629) :=
  EmptyBox.join 1 26411 case15rlrlrrllllllllrl case15rlrlrrllllllllrr

theorem case15rlrlrrllllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) 19 15906) :=
  EmptyBox.join 4 23629 case15rlrlrrlllllllll case15rlrlrrllllllllr

theorem case15rlrlrrlllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) :=
  EmptyBox.join 19 15906 case15rlrlrrllllllll case15rlrlrrlllllllr

theorem case15rlrlrrllllllrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) 5 23252) 20 6778) 4 23122) 28 60016) 19 10930) :=
  EmptyBox.join 5 21011 case15rlrlrrllllllrllllll case15rlrlrrllllllrlllllr

theorem case15rlrlrrllllllrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) 5 23252) 20 6778) 4 23122) 28 60016) :=
  EmptyBox.join 19 10930 case15rlrlrrllllllrlllll case15rlrlrrllllllrllllr

theorem case15rlrlrrllllllrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) 5 23252) 20 6778) 4 23122) :=
  EmptyBox.join 28 60016 case15rlrlrrllllllrllll case15rlrlrrllllllrlllr

theorem case15rlrlrrllllllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) 5 23252) 20 6778) :=
  EmptyBox.join 4 23122 case15rlrlrrllllllrlll case15rlrlrrllllllrllr

theorem case15rlrlrrllllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) 5 23252) :=
  EmptyBox.join 20 6778 case15rlrlrrllllllrll case15rlrlrrllllllrlr

theorem case15rlrlrrllllllrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) 5 23252) 4 23629) 19 15850) 28 59888) :=
  EmptyBox.join 2 19180 case15rlrlrrllllllrrllll case15rlrlrrllllllrrlllr

theorem case15rlrlrrllllllrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) 5 23252) 4 23629) 19 15850) :=
  EmptyBox.join 28 59888 case15rlrlrrllllllrrlll case15rlrlrrllllllrrllr

theorem case15rlrlrrllllllrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) 5 23252) 4 23629) :=
  EmptyBox.join 19 15850 case15rlrlrrllllllrrll case15rlrlrrllllllrrlr

theorem case15rlrlrrllllllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) 5 23252) :=
  EmptyBox.join 4 23629 case15rlrlrrllllllrrl case15rlrlrrllllllrrr

theorem case15rlrlrrllllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) 3 11909) :=
  EmptyBox.join 5 23252 case15rlrlrrllllllrl case15rlrlrrllllllrr

theorem case15rlrlrrllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) 29 52831) :=
  EmptyBox.join 3 11909 case15rlrlrrlllllll case15rlrlrrllllllr

theorem case15rlrlrrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) 2 21205) :=
  EmptyBox.join 29 52831 case15rlrlrrllllll case15rlrlrrlllllr

theorem case15rlrlrrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) 20 15431) :=
  EmptyBox.join 2 21205 case15rlrlrrlllll case15rlrlrrllllr

theorem case15rlrlrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27863) :=
  EmptyBox.join 20 15431 case15rlrlrrllll case15rlrlrrlllr

theorem case15rlrlrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) :=
  EmptyBox.join 2 27863 case15rlrlrrlll case15rlrlrrllr

theorem case15rlrlrrlrlllllrllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27399) 20 16389) 28 61953) 2 21010) 29 52831) 3 10976) 2 18905) 29 41801) 4 23629) 1 26870) :=
  EmptyBox.join 3 13965 case15rlrlrrlrlllllrllrll case15rlrlrrlrlllllrllrlr

theorem case15rlrlrrlrlllllrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27399) 20 16389) 28 61953) 2 21010) 29 52831) 3 10976) 2 18905) 29 41801) 4 23629) :=
  EmptyBox.join 1 26870 case15rlrlrrlrlllllrllrl case15rlrlrrlrlllllrllrr

theorem case15rlrlrrlrlllllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27399) 20 16389) 28 61953) 2 21010) 29 52831) 3 10976) 2 18905) 29 41801) :=
  EmptyBox.join 4 23629 case15rlrlrrlrlllllrlll case15rlrlrrlrlllllrllr

theorem case15rlrlrrlrlllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27399) 20 16389) 28 61953) 2 21010) 29 52831) 3 10976) 2 18905) :=
  EmptyBox.join 29 41801 case15rlrlrrlrlllllrll case15rlrlrrlrlllllrlr

theorem case15rlrlrrlrlllllrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27399) 20 16389) 28 61953) 2 21010) 29 52831) 3 10976) 2 18905) :=
  EmptyBox.join 4 23629 case15rlrlrrlrlllllrrl case15rlrlrrlrlllllrrr

theorem case15rlrlrrlrlllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27399) 20 16389) 28 61953) 2 21010) 29 52831) 3 10976) :=
  EmptyBox.join 2 18905 case15rlrlrrlrlllllrl case15rlrlrrlrlllllrr

theorem case15rlrlrrlrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27399) 20 16389) 28 61953) 2 21010) 29 52831) :=
  EmptyBox.join 3 10976 case15rlrlrrlrllllll case15rlrlrrlrlllllr

theorem case15rlrlrrlrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27399) 20 16389) 28 61953) 2 21010) :=
  EmptyBox.join 29 52831 case15rlrlrrlrlllll case15rlrlrrlrllllr

theorem case15rlrlrrlrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27399) 20 16389) 28 61953) :=
  EmptyBox.join 2 21010 case15rlrlrrlrllll case15rlrlrrlrlllr

theorem case15rlrlrrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27399) 20 16389) :=
  EmptyBox.join 28 61953 case15rlrlrrlrlll case15rlrlrrlrllr

theorem case15rlrlrrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 2 27399) :=
  EmptyBox.join 20 16389 case15rlrlrrlrll case15rlrlrrlrlr

theorem case15rlrlrrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) :=
  EmptyBox.join 2 27399 case15rlrlrrlrl case15rlrlrrlrr

theorem case15rlrlrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) :=
  EmptyBox.join 5 26988 case15rlrlrrll case15rlrlrrlr

theorem case15rlrlrrrllllllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 4 29696) 28 49564) 29 41801) 2 21372) 5 21599) :=
  EmptyBox.join 4 28120 case15rlrlrrrlllllllllll case15rlrlrrrllllllllllr

theorem case15rlrlrrrlllllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 4 29696) 28 49564) 29 41801) 2 21372) :=
  EmptyBox.join 5 21599 case15rlrlrrrllllllllll case15rlrlrrrlllllllllr

theorem case15rlrlrrrllllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 4 29696) 28 49564) 29 41801) :=
  EmptyBox.join 2 21372 case15rlrlrrrlllllllll case15rlrlrrrllllllllr

theorem case15rlrlrrrlllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 4 29696) 28 49564) :=
  EmptyBox.join 29 41801 case15rlrlrrrllllllll case15rlrlrrrlllllllr

theorem case15rlrlrrrllllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 4 29696) :=
  EmptyBox.join 28 49564 case15rlrlrrrlllllll case15rlrlrrrllllllr

theorem case15rlrlrrrlllllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 4 29696) 28 44878) 29 41801) :=
  EmptyBox.join 5 21624 case15rlrlrrrlllllrlll case15rlrlrrrlllllrllr

theorem case15rlrlrrrlllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 4 29696) 28 44878) :=
  EmptyBox.join 29 41801 case15rlrlrrrlllllrll case15rlrlrrrlllllrlr

theorem case15rlrlrrrlllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 4 29696) :=
  EmptyBox.join 28 44878 case15rlrlrrrlllllrl case15rlrlrrrlllllrr

theorem case15rlrlrrrlllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) :=
  EmptyBox.join 4 29696 case15rlrlrrrllllll case15rlrlrrrlllllr

theorem case15rlrlrrrllllrlrllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 1 24225) 4 29661) 28 46532) 29 41801) 3 8822) :=
  EmptyBox.join 4 30966 case15rlrlrrrllllrlrllrl case15rlrlrrrllllrlrllrr

theorem case15rlrlrrrllllrlrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 1 24225) 4 29661) 28 46532) 29 41801) :=
  EmptyBox.join 3 8822 case15rlrlrrrllllrlrlll case15rlrlrrrllllrlrllr

theorem case15rlrlrrrllllrlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 1 24225) 4 29661) 28 46532) :=
  EmptyBox.join 29 41801 case15rlrlrrrllllrlrll case15rlrlrrrllllrlrlr

theorem case15rlrlrrrllllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 1 24225) 4 29661) :=
  EmptyBox.join 28 46532 case15rlrlrrrllllrlrl case15rlrlrrrllllrlrr

theorem case15rlrlrrrllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) 1 24225) :=
  EmptyBox.join 4 29661 case15rlrlrrrllllrll case15rlrlrrrllllrlr

theorem case15rlrlrrrllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) 5 23635) :=
  EmptyBox.join 1 24225 case15rlrlrrrllllrl case15rlrlrrrllllrr

theorem case15rlrlrrrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) 29 52831) :=
  EmptyBox.join 5 23635 case15rlrlrrrlllll case15rlrlrrrllllr

theorem case15rlrlrrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) 2 23411) :=
  EmptyBox.join 29 52831 case15rlrlrrrllll case15rlrlrrrlllr

theorem case15rlrlrrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 15895) :=
  EmptyBox.join 2 23411 case15rlrlrrrlll case15rlrlrrrllr

theorem case15rlrlrrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) :=
  EmptyBox.join 20 15895 case15rlrlrrrll case15rlrlrrrlr

theorem case15rlrlrrrrllllrllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 16593) 2 23816) 29 52831) 1 24795) 4 29410) 28 48418) 29 41801) 19 16125) 2 19505) 3 10130) :=
  EmptyBox.join 5 29869 case15rlrlrrrrllllrllllrl case15rlrlrrrrllllrllllrr

theorem case15rlrlrrrrllllrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 16593) 2 23816) 29 52831) 1 24795) 4 29410) 28 48418) 29 41801) 19 16125) 2 19505) :=
  EmptyBox.join 3 10130 case15rlrlrrrrllllrlllll case15rlrlrrrrllllrllllr

theorem case15rlrlrrrrllllrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 16593) 2 23816) 29 52831) 1 24795) 4 29410) 28 48418) 29 41801) 19 16125) :=
  EmptyBox.join 2 19505 case15rlrlrrrrllllrllll case15rlrlrrrrllllrlllr

theorem case15rlrlrrrrllllrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 16593) 2 23816) 29 52831) 1 24795) 4 29410) 28 48418) 29 41801) :=
  EmptyBox.join 19 16125 case15rlrlrrrrllllrlll case15rlrlrrrrllllrllr

theorem case15rlrlrrrrllllrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 16593) 2 23816) 29 52831) 1 24795) 4 29410) 28 48418) 29 41801) :=
  EmptyBox.join 5 29416 case15rlrlrrrrllllrlrl case15rlrlrrrrllllrlrr

theorem case15rlrlrrrrllllrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 16593) 2 23816) 29 52831) 1 24795) 4 29410) 28 48418) :=
  EmptyBox.join 29 41801 case15rlrlrrrrllllrll case15rlrlrrrrllllrlr

theorem case15rlrlrrrrllllr : EmptyBox (config 16 15) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 16593) 2 23816) 29 52831) 1 24795) 4 29410) :=
  EmptyBox.join 28 48418 case15rlrlrrrrllllrl case15rlrlrrrrllllrr

theorem case15rlrlrrrrllll : EmptyBox (config 16 15) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 16593) 2 23816) 29 52831) 1 24795) :=
  EmptyBox.join 4 29410 case15rlrlrrrrlllll case15rlrlrrrrllllr

theorem case15rlrlrrrrlll : EmptyBox (config 16 15) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 16593) 2 23816) 29 52831) :=
  EmptyBox.join 1 24795 case15rlrlrrrrllll case15rlrlrrrrlllr

theorem case15rlrlrrrrll : EmptyBox (config 16 15) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 16593) 2 23816) :=
  EmptyBox.join 29 52831 case15rlrlrrrrlll case15rlrlrrrrllr

theorem case15rlrlrrrrl : EmptyBox (config 16 15) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) 20 16593) :=
  EmptyBox.join 2 23816 case15rlrlrrrrll case15rlrlrrrrlr

theorem case15rlrlrrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) 5 26988) :=
  EmptyBox.join 20 16593 case15rlrlrrrrl case15rlrlrrrrr

theorem case15rlrlrrr : EmptyBox (config 16 15) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) 4 26978) :=
  EmptyBox.join 5 26988 case15rlrlrrrl case15rlrlrrrr

theorem case15rlrlrr : EmptyBox (config 16 15) (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) 3 5729) :=
  EmptyBox.join 4 26978 case15rlrlrrl case15rlrlrrr

theorem case15rlrlr : EmptyBox (config 16 15) (setLo (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) 29 33813) :=
  EmptyBox.join 3 5729 case15rlrlrl case15rlrlrr

theorem case15rlrl : EmptyBox (config 16 15) (setHi (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) 29 79093) :=
  EmptyBox.join 29 33813 case15rlrll case15rlrlr

theorem case15rlr : EmptyBox (config 16 15) (setLo (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) 4 19005) :=
  EmptyBox.join 29 79093 case15rlrl case15rlrr

theorem case15rl : EmptyBox (config 16 15) (setHi (setLo (seed (config 16 15)) 5 19005) 20 23233) :=
  EmptyBox.join 4 19005 case15rll case15rlr

theorem case15r : EmptyBox (config 16 15) (setLo (seed (config 16 15)) 5 19005) :=
  EmptyBox.join 20 23233 case15rl case15rr

theorem case15 : EmptyBox (config 16 15) (seed (config 16 15)) :=
  EmptyBox.join 5 19005 case15l case15r

theorem done15 : rejects (config 16 15) := EmptyBox.done case15

theorem case20llllll : EmptyBox (config 16 20) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 5 11023) :=
  EmptyBox.join 4 6393 case20lllllll case20llllllr

theorem case20lllllrlrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 5 11023) 20 10485) 29 21439) 28 92329) 4 6393) :=
  EmptyBox.join 29 32926 case20lllllrlrlrl case20lllllrlrlrr

theorem case20lllllrlrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 5 11023) 20 10485) 29 21439) 28 92329) :=
  EmptyBox.join 4 6393 case20lllllrlrll case20lllllrlrlr

theorem case20lllllrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 5 11023) 20 10485) 29 21439) :=
  EmptyBox.join 28 92329 case20lllllrlrl case20lllllrlrr

theorem case20lllllrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 5 11023) 20 10485) :=
  EmptyBox.join 29 21439 case20lllllrll case20lllllrlr

theorem case20lllllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 5 11023) :=
  EmptyBox.join 20 10485 case20lllllrl case20lllllrr

theorem case20lllll : EmptyBox (config 16 20) (setHi (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) :=
  EmptyBox.join 5 11023 case20llllll case20lllllr

theorem case20llllrlrllrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 3 27609) 5 6210) 28 87827) 3 21098) 28 40451) 20 7314) :=
  EmptyBox.join 4 14375 case20llllrlrllrll case20llllrlrllrlr

theorem case20llllrlrllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 3 27609) 5 6210) 28 87827) 3 21098) 28 40451) :=
  EmptyBox.join 20 7314 case20llllrlrllrl case20llllrlrllrr

theorem case20llllrlrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 3 27609) 5 6210) 28 87827) 3 21098) :=
  EmptyBox.join 28 40451 case20llllrlrlll case20llllrlrllr

theorem case20llllrlrlrr : EmptyBox (config 16 20) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 3 27609) 5 6210) 28 87827) 3 21098) 5 10531) :=
  EmptyBox.join 5 15446 case20llllrlrlrrl case20llllrlrlrrr

theorem case20llllrlrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 3 27609) 5 6210) 28 87827) 3 21098) :=
  EmptyBox.join 5 10531 case20llllrlrlrl case20llllrlrlrr

theorem case20llllrlrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 3 27609) 5 6210) 28 87827) :=
  EmptyBox.join 3 21098 case20llllrlrll case20llllrlrlr

theorem case20llllrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 3 27609) 5 6210) :=
  EmptyBox.join 28 87827 case20llllrlrl case20llllrlrr

theorem case20llllrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 3 27609) :=
  EmptyBox.join 5 6210 case20llllrll case20llllrlr

theorem case20llllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) :=
  EmptyBox.join 3 27609 case20llllrl case20llllrr

theorem case20llll : EmptyBox (config 16 20) (setHi (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) :=
  EmptyBox.join 4 11023 case20lllll case20llllr

theorem case20lllrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) :=
  EmptyBox.join 29 21086 case20lllrll case20lllrlr

theorem case20lllrrlrlll : EmptyBox (config 16 20) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 2 10366) 28 86867) 5 24785) 19 8401) :=
  EmptyBox.join 4 15007 case20lllrrlrllll case20lllrrlrlllr

theorem case20lllrrlrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 2 10366) 28 86867) 5 24785) :=
  EmptyBox.join 19 8401 case20lllrrlrlll case20lllrrlrllr

theorem case20lllrrlrlrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 2 10366) 28 86867) 5 24785) 19 10966) :=
  EmptyBox.join 4 15653 case20lllrrlrlrll case20lllrrlrlrlr

theorem case20lllrrlrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 2 10366) 28 86867) 5 24785) :=
  EmptyBox.join 19 10966 case20lllrrlrlrl case20lllrrlrlrr

theorem case20lllrrlrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 2 10366) 28 86867) :=
  EmptyBox.join 5 24785 case20lllrrlrll case20lllrrlrlr

theorem case20lllrrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 2 10366) :=
  EmptyBox.join 28 86867 case20lllrrlrl case20lllrrlrr

theorem case20lllrrl : EmptyBox (config 16 20) (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) :=
  EmptyBox.join 2 10366 case20lllrrll case20lllrrlr

theorem case20lllrrrllllllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26226) 20 12728) 29 26364) 28 65287) 2 10920) :=
  EmptyBox.join 4 13317 case20lllrrrllllllrl case20lllrrrllllllrr

theorem case20lllrrrllllll : EmptyBox (config 16 20) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26226) 20 12728) 29 26364) 28 65287) :=
  EmptyBox.join 2 10920 case20lllrrrlllllll case20lllrrrllllllr

theorem case20lllrrrlllll : EmptyBox (config 16 20) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26226) 20 12728) 29 26364) :=
  EmptyBox.join 28 65287 case20lllrrrllllll case20lllrrrlllllr

theorem case20lllrrrllll : EmptyBox (config 16 20) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26226) 20 12728) :=
  EmptyBox.join 29 26364 case20lllrrrlllll case20lllrrrllllr

theorem case20lllrrrlll : EmptyBox (config 16 20) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26226) :=
  EmptyBox.join 20 12728 case20lllrrrllll case20lllrrrlllr

theorem case20lllrrrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) :=
  EmptyBox.join 5 26226 case20lllrrrlll case20lllrrrllr

theorem case20lllrrrlrllrlllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26988) 28 71158) 2 8480) 3 27867) 5 23635) 20 10440) 28 37375) :=
  EmptyBox.join 5 21540 case20lllrrrlrllrlllrl case20lllrrrlrllrlllrr

theorem case20lllrrrlrllrlll : EmptyBox (config 16 20) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26988) 28 71158) 2 8480) 3 27867) 5 23635) 20 10440) :=
  EmptyBox.join 28 37375 case20lllrrrlrllrllll case20lllrrrlrllrlllr

theorem case20lllrrrlrllrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26988) 28 71158) 2 8480) 3 27867) 5 23635) :=
  EmptyBox.join 20 10440 case20lllrrrlrllrlll case20lllrrrlrllrllr

theorem case20lllrrrlrllrlrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26988) 28 71158) 2 8480) 3 27867) 5 23635) 20 11941) :=
  EmptyBox.join 29 26535 case20lllrrrlrllrlrll case20lllrrrlrllrlrlr

theorem case20lllrrrlrllrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26988) 28 71158) 2 8480) 3 27867) 5 23635) :=
  EmptyBox.join 20 11941 case20lllrrrlrllrlrl case20lllrrrlrllrlrr

theorem case20lllrrrlrllrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26988) 28 71158) 2 8480) 3 27867) :=
  EmptyBox.join 5 23635 case20lllrrrlrllrll case20lllrrrlrllrlr

theorem case20lllrrrlrllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26988) 28 71158) 2 8480) :=
  EmptyBox.join 3 27867 case20lllrrrlrllrl case20lllrrrlrllrr

theorem case20lllrrrlrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26988) 28 71158) :=
  EmptyBox.join 2 8480 case20lllrrrlrlll case20lllrrrlrllr

theorem case20lllrrrlrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26988) :=
  EmptyBox.join 28 71158 case20lllrrrlrll case20lllrrrlrlr

theorem case20lllrrrlrr : EmptyBox (config 16 20) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) 5 26988) :=
  EmptyBox.join 29 25973 case20lllrrrlrrl case20lllrrrlrrr

theorem case20lllrrrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) 4 15265) :=
  EmptyBox.join 5 26988 case20lllrrrlrl case20lllrrrlrr

theorem case20lllrrrl : EmptyBox (config 16 20) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) 29 32722) :=
  EmptyBox.join 4 15265 case20lllrrrll case20lllrrrlr

theorem case20lllrrr : EmptyBox (config 16 20) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) 29 21086) :=
  EmptyBox.join 29 32722 case20lllrrrl case20lllrrrr

theorem case20lllrr : EmptyBox (config 16 20) (setLo (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) 4 11023) :=
  EmptyBox.join 29 21086 case20lllrrl case20lllrrr

theorem case20lllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) 5 19005) :=
  EmptyBox.join 4 11023 case20lllrl case20lllrr

theorem case20lll : EmptyBox (config 16 20) (setHi (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) 29 48790) :=
  EmptyBox.join 5 19005 case20llll case20lllr

theorem case20ll : EmptyBox (config 16 20) (setHi (setHi (seed (config 16 20)) 4 19005) 20 20058) :=
  EmptyBox.join 29 48790 case20lll case20llr

theorem case20l : EmptyBox (config 16 20) (setHi (seed (config 16 20)) 4 19005) :=
  EmptyBox.join 20 20058 case20ll case20lr

theorem case20rlrlllllrllrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 3 23605) 5 18020) 20 10011) 29 34939) 2 7138) 28 80580) 4 21786) :=
  EmptyBox.join 5 21160 case20rlrlllllrllrlll case20rlrlllllrllrllr

theorem case20rlrlllllrllrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 3 23605) 5 18020) 20 10011) 29 34939) 2 7138) 28 80580) :=
  EmptyBox.join 4 21786 case20rlrlllllrllrll case20rlrlllllrllrlr

theorem case20rlrlllllrllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 3 23605) 5 18020) 20 10011) 29 34939) 2 7138) :=
  EmptyBox.join 28 80580 case20rlrlllllrllrl case20rlrlllllrllrr

theorem case20rlrlllllrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 3 23605) 5 18020) 20 10011) 29 34939) :=
  EmptyBox.join 2 7138 case20rlrlllllrlll case20rlrlllllrllr

theorem case20rlrlllllrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 3 23605) 5 18020) 20 10011) :=
  EmptyBox.join 29 34939 case20rlrlllllrll case20rlrlllllrlr

theorem case20rlrlllllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 3 23605) 5 18020) :=
  EmptyBox.join 20 10011 case20rlrlllllrl case20rlrlllllrr

theorem case20rlrlllll : EmptyBox (config 16 20) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 3 23605) :=
  EmptyBox.join 5 18020 case20rlrllllll case20rlrlllllr

theorem case20rlrllll : EmptyBox (config 16 20) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) :=
  EmptyBox.join 3 23605 case20rlrlllll case20rlrllllr

theorem case20rlrlllrlrrllllll : EmptyBox (config 16 20) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) 5 26574) 19 8272) :=
  EmptyBox.join 4 20213 case20rlrlllrlrrlllllll case20rlrlllrlrrllllllr

theorem case20rlrlllrlrrlllll : EmptyBox (config 16 20) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) 5 26574) :=
  EmptyBox.join 19 8272 case20rlrlllrlrrllllll case20rlrlllrlrrlllllr

theorem case20rlrlllrlrrllll : EmptyBox (config 16 20) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) :=
  EmptyBox.join 5 26574 case20rlrlllrlrrlllll case20rlrlllrlrrllllr

theorem case20rlrlllrlrrlll : EmptyBox (config 16 20) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) :=
  EmptyBox.join 29 24504 case20rlrlllrlrrllll case20rlrlllrlrrlllr

theorem case20rlrlllrlrrllrllrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 3 24141) 29 24504) 2 11417) 19 8552) 5 26440) :=
  EmptyBox.join 4 23399 case20rlrlllrlrrllrllrlrl case20rlrlllrlrrllrllrlrr

theorem case20rlrlllrlrrllrllrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 3 24141) 29 24504) 2 11417) 19 8552) :=
  EmptyBox.join 5 26440 case20rlrlllrlrrllrllrll case20rlrlllrlrrllrllrlr

theorem case20rlrlllrlrrllrllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 3 24141) 29 24504) 2 11417) :=
  EmptyBox.join 19 8552 case20rlrlllrlrrllrllrl case20rlrlllrlrrllrllrr

theorem case20rlrlllrlrrllrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 3 24141) 29 24504) :=
  EmptyBox.join 2 11417 case20rlrlllrlrrllrlll case20rlrlllrlrrllrllr

theorem case20rlrlllrlrrllrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 3 24141) :=
  EmptyBox.join 29 24504 case20rlrlllrlrrllrll case20rlrlllrlrrllrlr

theorem case20rlrlllrlrrllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) :=
  EmptyBox.join 3 24141 case20rlrlllrlrrllrl case20rlrlllrlrrllrr

theorem case20rlrlllrlrrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) :=
  EmptyBox.join 4 21786 case20rlrlllrlrrlll case20rlrlllrlrrllr

theorem case20rlrlllrlrrlrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) :=
  EmptyBox.join 4 20211 case20rlrlllrlrrlrlll case20rlrlllrlrrlrllr

theorem case20rlrlllrlrrlrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) :=
  EmptyBox.join 29 24504 case20rlrlllrlrrlrll case20rlrlllrlrrlrlr

theorem case20rlrlllrlrrlrrlll : EmptyBox (config 16 20) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) 4 23399) 19 9479) :=
  EmptyBox.join 29 21903 case20rlrlllrlrrlrrllll case20rlrlllrlrrlrrlllr

theorem case20rlrlllrlrrlrrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) 4 23399) :=
  EmptyBox.join 19 9479 case20rlrlllrlrrlrrlll case20rlrlllrlrrlrrllr

theorem case20rlrlllrlrrlrrlrllllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) 4 23399) 5 31122) 19 8889) 29 21807) 3 23859) 2 12995) :=
  EmptyBox.join 4 24335 case20rlrlllrlrrlrrlrllllrl case20rlrlllrlrrlrrlrllllrr

theorem case20rlrlllrlrrlrrlrllll : EmptyBox (config 16 20) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) 4 23399) 5 31122) 19 8889) 29 21807) 3 23859) :=
  EmptyBox.join 2 12995 case20rlrlllrlrrlrrlrlllll case20rlrlllrlrrlrrlrllllr

theorem case20rlrlllrlrrlrrlrlll : EmptyBox (config 16 20) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) 4 23399) 5 31122) 19 8889) 29 21807) :=
  EmptyBox.join 3 23859 case20rlrlllrlrrlrrlrllll case20rlrlllrlrrlrrlrlllr

theorem case20rlrlllrlrrlrrlrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) 4 23399) 5 31122) 19 8889) :=
  EmptyBox.join 29 21807 case20rlrlllrlrrlrrlrlll case20rlrlllrlrrlrrlrllr

theorem case20rlrlllrlrrlrrlrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) 4 23399) 5 31122) :=
  EmptyBox.join 19 8889 case20rlrlllrlrrlrrlrll case20rlrlllrlrrlrrlrlr

theorem case20rlrlllrlrrlrrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) 4 23399) :=
  EmptyBox.join 5 31122 case20rlrlllrlrrlrrlrl case20rlrlllrlrrlrrlrr

theorem case20rlrlllrlrrlrrl : EmptyBox (config 16 20) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) :=
  EmptyBox.join 4 23399 case20rlrlllrlrrlrrll case20rlrlllrlrrlrrlr

theorem case20rlrlllrlrrlrrr : EmptyBox (config 16 20) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) 29 24504) :=
  EmptyBox.join 29 27680 case20rlrlllrlrrlrrrl case20rlrlllrlrrlrrrr

theorem case20rlrlllrlrrlrr : EmptyBox (config 16 20) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) 4 21786) :=
  EmptyBox.join 29 24504 case20rlrlllrlrrlrrl case20rlrlllrlrrlrrr

theorem case20rlrlllrlrrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) 5 28848) :=
  EmptyBox.join 4 21786 case20rlrlllrlrrlrl case20rlrlllrlrrlrr

theorem case20rlrlllrlrrl : EmptyBox (config 16 20) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) 28 70912) :=
  EmptyBox.join 5 28848 case20rlrlllrlrrll case20rlrlllrlrrlr

theorem case20rlrlllrlrr : EmptyBox (config 16 20) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) 2 9058) :=
  EmptyBox.join 28 70912 case20rlrlllrlrrl case20rlrlllrlrrr

theorem case20rlrlllrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) 29 19028) :=
  EmptyBox.join 2 9058 case20rlrlllrlrl case20rlrlllrlrr

theorem case20rlrlllrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) 29 32065) :=
  EmptyBox.join 29 19028 case20rlrlllrll case20rlrlllrlr

theorem case20rlrlllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) 5 23434) :=
  EmptyBox.join 29 32065 case20rlrlllrl case20rlrlllrr

theorem case20rlrlll : EmptyBox (config 16 20) (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) 20 15919) :=
  EmptyBox.join 5 23434 case20rlrllll case20rlrlllr

theorem case20rlrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 74931) :=
  EmptyBox.join 20 15919 case20rlrlll case20rlrllr

theorem case20rlrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) :=
  EmptyBox.join 29 74931 case20rlrll case20rlrlr

theorem case20rlrrlllrrlll : EmptyBox (config 16 20) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 28 75245) :=
  EmptyBox.join 4 28626 case20rlrrlllrrllll case20rlrrlllrrlllr

theorem case20rlrrlllrrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) :=
  EmptyBox.join 28 75245 case20rlrrlllrrlll case20rlrrlllrrllr

theorem case20rlrrlllrrlrrlllrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 29 18004) 28 66862) 4 28626) 29 23168) 2 12126) 19 8853) :=
  EmptyBox.join 5 31043 case20rlrrlllrrlrrlllrll case20rlrrlllrrlrrlllrlr

theorem case20rlrrlllrrlrrlllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 29 18004) 28 66862) 4 28626) 29 23168) 2 12126) :=
  EmptyBox.join 19 8853 case20rlrrlllrrlrrlllrl case20rlrrlllrrlrrlllrr

theorem case20rlrrlllrrlrrlll : EmptyBox (config 16 20) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 29 18004) 28 66862) 4 28626) 29 23168) :=
  EmptyBox.join 2 12126 case20rlrrlllrrlrrllll case20rlrrlllrrlrrlllr

theorem case20rlrrlllrrlrrllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 29 18004) 28 66862) 4 28626) 29 23168) :=
  EmptyBox.join 29 26163 case20rlrrlllrrlrrllrl case20rlrrlllrrlrrllrr

theorem case20rlrrlllrrlrrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 29 18004) 28 66862) 4 28626) :=
  EmptyBox.join 29 23168 case20rlrrlllrrlrrlll case20rlrrlllrrlrrllr

theorem case20rlrrlllrrlrrlrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 29 18004) 28 66862) 4 28626) 29 23168) 2 11348) :=
  EmptyBox.join 4 30366 case20rlrrlllrrlrrlrlrl case20rlrrlllrrlrrlrlrr

theorem case20rlrrlllrrlrrlrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 29 18004) 28 66862) 4 28626) 29 23168) :=
  EmptyBox.join 2 11348 case20rlrrlllrrlrrlrll case20rlrrlllrrlrrlrlr

theorem case20rlrrlllrrlrrlrrr : EmptyBox (config 16 20) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 29 18004) 28 66862) 4 28626) 29 23168) 2 10901) :=
  EmptyBox.join 4 30366 case20rlrrlllrrlrrlrrrl case20rlrrlllrrlrrlrrrr

theorem case20rlrrlllrrlrrlrr : EmptyBox (config 16 20) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 29 18004) 28 66862) 4 28626) 29 23168) :=
  EmptyBox.join 2 10901 case20rlrrlllrrlrrlrrl case20rlrrlllrrlrrlrrr

theorem case20rlrrlllrrlrrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 29 18004) 28 66862) 4 28626) :=
  EmptyBox.join 29 23168 case20rlrrlllrrlrrlrl case20rlrrlllrrlrrlrr

theorem case20rlrrlllrrlrrl : EmptyBox (config 16 20) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 29 18004) 28 66862) :=
  EmptyBox.join 4 28626 case20rlrrlllrrlrrll case20rlrrlllrrlrrlr

theorem case20rlrrlllrrlrr : EmptyBox (config 16 20) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) 29 18004) :=
  EmptyBox.join 28 66862 case20rlrrlllrrlrrl case20rlrrlllrrlrrr

theorem case20rlrrlllrrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 5 28832) :=
  EmptyBox.join 29 18004 case20rlrrlllrrlrl case20rlrrlllrrlrr

theorem case20rlrrlllrrl : EmptyBox (config 16 20) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) :=
  EmptyBox.join 5 28832 case20rlrrlllrrll case20rlrrlllrrlr

theorem case20rlrrlllrrrrlrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 2 9493) 28 57613) 5 28705) 29 50148) 29 38636) :=
  EmptyBox.join 4 28626 case20rlrrlllrrrrlrlll case20rlrrlllrrrrlrllr

theorem case20rlrrlllrrrrlrl : EmptyBox (config 16 20) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 2 9493) 28 57613) 5 28705) 29 50148) :=
  EmptyBox.join 29 38636 case20rlrrlllrrrrlrll case20rlrrlllrrrrlrlr

theorem case20rlrrlllrrrrlr : EmptyBox (config 16 20) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 2 9493) 28 57613) 5 28705) :=
  EmptyBox.join 29 50148 case20rlrrlllrrrrlrl case20rlrrlllrrrrlrr

theorem case20rlrrlllrrrrl : EmptyBox (config 16 20) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 2 9493) 28 57613) :=
  EmptyBox.join 5 28705 case20rlrrlllrrrrll case20rlrrlllrrrrlr

theorem case20rlrrlllrrrr : EmptyBox (config 16 20) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) 2 9493) :=
  EmptyBox.join 28 57613 case20rlrrlllrrrrl case20rlrrlllrrrrr

theorem case20rlrrlllrrr : EmptyBox (config 16 20) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) 29 30300) :=
  EmptyBox.join 2 9493 case20rlrrlllrrrl case20rlrrlllrrrr

theorem case20rlrrlllrr : EmptyBox (config 16 20) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) 2 6080) :=
  EmptyBox.join 29 30300 case20rlrrlllrrl case20rlrrlllrrr

theorem case20rlrrlllr : EmptyBox (config 16 20) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) 5 23434) :=
  EmptyBox.join 2 6080 case20rlrrlllrl case20rlrrlllrr

theorem case20rlrrlll : EmptyBox (config 16 20) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) 3 23946) :=
  EmptyBox.join 5 23434 case20rlrrllll case20rlrrlllr

theorem case20rlrrll : EmptyBox (config 16 20) (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) 20 15772) :=
  EmptyBox.join 3 23946 case20rlrrlll case20rlrrllr

theorem case20rlrrl : EmptyBox (config 16 20) (setHi (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) 29 70729) :=
  EmptyBox.join 20 15772 case20rlrrll case20rlrrlr

theorem case20rlrr : EmptyBox (config 16 20) (setLo (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) 4 25627) :=
  EmptyBox.join 29 70729 case20rlrrl case20rlrrr

theorem case20rlr : EmptyBox (config 16 20) (setLo (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) 5 10543) :=
  EmptyBox.join 4 25627 case20rlrl case20rlrr

theorem case20rl : EmptyBox (config 16 20) (setHi (setLo (seed (config 16 20)) 4 19005) 3 27687) :=
  EmptyBox.join 5 10543 case20rll case20rlr

theorem case20r : EmptyBox (config 16 20) (setLo (seed (config 16 20)) 4 19005) :=
  EmptyBox.join 3 27687 case20rl case20rr

theorem case20 : EmptyBox (config 16 20) (seed (config 16 20)) :=
  EmptyBox.join 4 19005 case20l case20r

theorem done20 : rejects (config 16 20) := EmptyBox.done case20
