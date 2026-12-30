module

public import PeakReview.Proofs.Atlas.R08.Part0059
public import PeakReview.Proofs.Atlas.R08.Tests0060
public import PeakReview.Proofs.Atlas.R08.Tests0061
public import PeakReview.Proofs.Atlas.R08.Tests0062
public import PeakReview.Proofs.Atlas.R08.Tests0063
public import PeakReview.Proofs.Atlas.R08.Tests0064
public import PeakReview.Proofs.Atlas.R08.Tests0065
public import PeakReview.Proofs.Atlas.R08.Tests0066
public import PeakReview.Proofs.Atlas.R08.Tests0067
public import PeakReview.Proofs.Atlas.R08.Tests0068
public import PeakReview.Proofs.Atlas.R08.Tests0069
public import PeakReview.Proofs.Atlas.R08.Tests0070
public import PeakReview.Proofs.Atlas.R08.Tests0071

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case30lrllllrrrrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 4 24879) 3 9503) 2 4607) 4 28192) 29 28728) 29 37154) 2 7104) 20 9333) :=
  EmptyBox.join 3 13494 case30lrllllrrrrrrrll case30lrllllrrrrrrrlr

theorem case30lrllllrrrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 4 24879) 3 9503) 2 4607) 4 28192) 29 28728) 29 37154) 2 7104) :=
  EmptyBox.join 20 9333 case30lrllllrrrrrrrl case30lrllllrrrrrrrr

theorem case30lrllllrrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 4 24879) 3 9503) 2 4607) 4 28192) 29 28728) 29 37154) :=
  EmptyBox.join 2 7104 case30lrllllrrrrrrl case30lrllllrrrrrrr

theorem case30lrllllrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 4 24879) 3 9503) 2 4607) 4 28192) 29 28728) :=
  EmptyBox.join 29 37154 case30lrllllrrrrrl case30lrllllrrrrrr

theorem case30lrllllrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 4 24879) 3 9503) 2 4607) 4 28192) :=
  EmptyBox.join 29 28728 case30lrllllrrrrl case30lrllllrrrrr

theorem case30lrllllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 4 24879) 3 9503) 2 4607) :=
  EmptyBox.join 4 28192 case30lrllllrrrl case30lrllllrrrr

theorem case30lrllllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 4 24879) 3 9503) :=
  EmptyBox.join 2 4607 case30lrllllrrl case30lrllllrrr

theorem case30lrllllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 4 24879) :=
  EmptyBox.join 3 9503 case30lrllllrl case30lrllllrr

theorem case30lrllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) :=
  EmptyBox.join 4 24879 case30lrlllll case30lrllllr

theorem case30lrlllrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 9503) :=
  EmptyBox.join 4 24785 case30lrlllrlllrl case30lrlllrlllrr

theorem case30lrlllrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) :=
  EmptyBox.join 3 9503 case30lrlllrllll case30lrlllrlllr

theorem case30lrlllrllrrlrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 5 11023) 3 8908) 3 13244) 29 68845) :=
  EmptyBox.join 2 6350 case30lrlllrllrrlrrlll case30lrlllrllrrlrrllr

theorem case30lrlllrllrrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 5 11023) 3 8908) 3 13244) :=
  EmptyBox.join 29 68845 case30lrlllrllrrlrrll case30lrlllrllrrlrrlr

theorem case30lrlllrllrrlrrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 5 11023) 3 8908) 3 13244) 11 19678) 4 21433) 29 68917) 2 7220) :=
  EmptyBox.join 1 25887 case30lrlllrllrrlrrrlrlrl case30lrlllrllrrlrrrlrlrr

theorem case30lrlllrllrrlrrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 5 11023) 3 8908) 3 13244) 11 19678) 4 21433) 29 68917) :=
  EmptyBox.join 2 7220 case30lrlllrllrrlrrrlrll case30lrlllrllrrlrrrlrlr

theorem case30lrlllrllrrlrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 5 11023) 3 8908) 3 13244) 11 19678) 4 21433) :=
  EmptyBox.join 29 68917 case30lrlllrllrrlrrrlrl case30lrlllrllrrlrrrlrr

theorem case30lrlllrllrrlrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 5 11023) 3 8908) 3 13244) 11 19678) :=
  EmptyBox.join 4 21433 case30lrlllrllrrlrrrll case30lrlllrllrrlrrrlr

theorem case30lrlllrllrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 5 11023) 3 8908) 3 13244) :=
  EmptyBox.join 11 19678 case30lrlllrllrrlrrrl case30lrlllrllrrlrrrr

theorem case30lrlllrllrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 5 11023) 3 8908) :=
  EmptyBox.join 3 13244 case30lrlllrllrrlrrl case30lrlllrllrrlrrr

theorem case30lrlllrllrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 5 11023) :=
  EmptyBox.join 3 8908 case30lrlllrllrrlrl case30lrlllrllrrlrr

theorem case30lrlllrllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) :=
  EmptyBox.join 5 11023 case30lrlllrllrrll case30lrlllrllrrlr

theorem case30lrlllrllrrrlrrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) 3 11746) 5 8304) 29 73577) 2 6350) 5 14511) 20 4546) :=
  EmptyBox.join 2 7674 case30lrlllrllrrrlrrlrrll case30lrlllrllrrrlrrlrrlr

theorem case30lrlllrllrrrlrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) 3 11746) 5 8304) 29 73577) 2 6350) 5 14511) 20 4546) :=
  EmptyBox.join 2 7682 case30lrlllrllrrrlrrlrrrl case30lrlllrllrrrlrrlrrrr

theorem case30lrlllrllrrrlrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) 3 11746) 5 8304) 29 73577) 2 6350) 5 14511) :=
  EmptyBox.join 20 4546 case30lrlllrllrrrlrrlrrl case30lrlllrllrrrlrrlrrr

theorem case30lrlllrllrrrlrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) 3 11746) 5 8304) 29 73577) 2 6350) :=
  EmptyBox.join 5 14511 case30lrlllrllrrrlrrlrl case30lrlllrllrrrlrrlrr

theorem case30lrlllrllrrrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) 3 11746) 5 8304) 29 73577) :=
  EmptyBox.join 2 6350 case30lrlllrllrrrlrrll case30lrlllrllrrrlrrlr

theorem case30lrlllrllrrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) 3 11746) 5 8304) :=
  EmptyBox.join 29 73577 case30lrlllrllrrrlrrl case30lrlllrllrrrlrrr

theorem case30lrlllrllrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) 3 11746) :=
  EmptyBox.join 5 8304 case30lrlllrllrrrlrl case30lrlllrllrrrlrr

theorem case30lrlllrllrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) :=
  EmptyBox.join 3 11746 case30lrlllrllrrrll case30lrlllrllrrrlr

theorem case30lrlllrllrrrrrrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) 3 11746) 5 10214) 2 6350) 29 68020) 4 30083) :=
  EmptyBox.join 5 15313 case30lrlllrllrrrrrrrlll case30lrlllrllrrrrrrrllr

theorem case30lrlllrllrrrrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) 3 11746) 5 10214) 2 6350) 29 68020) :=
  EmptyBox.join 4 30083 case30lrlllrllrrrrrrrll case30lrlllrllrrrrrrrlr

theorem case30lrlllrllrrrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) 3 11746) 5 10214) 2 6350) :=
  EmptyBox.join 29 68020 case30lrlllrllrrrrrrrl case30lrlllrllrrrrrrrr

theorem case30lrlllrllrrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) 3 11746) 5 10214) :=
  EmptyBox.join 2 6350 case30lrlllrllrrrrrrl case30lrlllrllrrrrrrr

theorem case30lrlllrllrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) 3 11746) :=
  EmptyBox.join 5 10214 case30lrlllrllrrrrrl case30lrlllrllrrrrrr

theorem case30lrlllrllrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) 4 28138) :=
  EmptyBox.join 3 11746 case30lrlllrllrrrrl case30lrlllrllrrrrr

theorem case30lrlllrllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) 4 24785) :=
  EmptyBox.join 4 28138 case30lrlllrllrrrl case30lrlllrllrrrr

theorem case30lrlllrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) 3 5341) :=
  EmptyBox.join 4 24785 case30lrlllrllrrl case30lrlllrllrrr

theorem case30lrlllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) 2 4067) :=
  EmptyBox.join 3 5341 case30lrlllrllrl case30lrlllrllrr

theorem case30lrlllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) 20 8255) :=
  EmptyBox.join 2 4067 case30lrlllrlll case30lrlllrllr

theorem case30lrlllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) 29 84139) :=
  EmptyBox.join 20 8255 case30lrlllrll case30lrlllrlr

theorem case30lrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) 29 48790) :=
  EmptyBox.join 29 84139 case30lrlllrl case30lrlllrr

theorem case30lrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 20 13499) :=
  EmptyBox.join 29 48790 case30lrllll case30lrlllr

theorem case30lrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) :=
  EmptyBox.join 20 13499 case30lrlll case30lrllr

theorem case30lrlrlrrllrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 26627) 3 11717) 20 6660) 20 4067) :=
  EmptyBox.join 3 14424 case30lrlrlrrllrllrlrl case30lrlrlrrllrllrlrr

theorem case30lrlrlrrllrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 26627) 3 11717) 20 6660) :=
  EmptyBox.join 20 4067 case30lrlrlrrllrllrll case30lrlrlrrllrllrlr

theorem case30lrlrlrrllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 26627) 3 11717) :=
  EmptyBox.join 20 6660 case30lrlrlrrllrllrl case30lrlrlrrllrllrr

theorem case30lrlrlrrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 26627) :=
  EmptyBox.join 3 11717 case30lrlrlrrllrlll case30lrlrlrrllrllr

theorem case30lrlrlrrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) :=
  EmptyBox.join 5 26627 case30lrlrlrrllrll case30lrlrlrrllrlr

theorem case30lrlrlrrllrrlrllllrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 9868) 20 5937) 3 11693) 4 29987) 1 25759) 5 20844) 20 2917) :=
  EmptyBox.join 2 8213 case30lrlrlrrllrrlrllllrrllrl case30lrlrlrrllrrlrllllrrllrr

theorem case30lrlrlrrllrrlrllllrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 9868) 20 5937) 3 11693) 4 29987) 1 25759) 5 20844) :=
  EmptyBox.join 20 2917 case30lrlrlrrllrrlrllllrrlll case30lrlrlrrllrrlrllllrrllr

theorem case30lrlrlrrllrrlrllllrrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 9868) 20 5937) 3 11693) 4 29987) 1 25759) 5 20844) 20 3816) 5 21910) :=
  EmptyBox.join 3 12543 case30lrlrlrrllrrlrllllrrlrrll case30lrlrlrrllrrlrllllrrlrrlr

theorem case30lrlrlrrllrrlrllllrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 9868) 20 5937) 3 11693) 4 29987) 1 25759) 5 20844) 20 3816) :=
  EmptyBox.join 5 21910 case30lrlrlrrllrrlrllllrrlrrl case30lrlrlrrllrrlrllllrrlrrr

theorem case30lrlrlrrllrrlrllllrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 9868) 20 5937) 3 11693) 4 29987) 1 25759) 5 20844) :=
  EmptyBox.join 20 3816 case30lrlrlrrllrrlrllllrrlrl case30lrlrlrrllrrlrllllrrlrr

theorem case30lrlrlrrllrrlrllllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 9868) 20 5937) 3 11693) 4 29987) 1 25759) :=
  EmptyBox.join 5 20844 case30lrlrlrrllrrlrllllrrll case30lrlrlrrllrrlrllllrrlr

theorem case30lrlrlrrllrrlrllllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 9868) 20 5937) 3 11693) 4 29987) :=
  EmptyBox.join 1 25759 case30lrlrlrrllrrlrllllrrl case30lrlrlrrllrrlrllllrrr

theorem case30lrlrlrrllrrlrllllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 9868) 20 5937) 3 11693) :=
  EmptyBox.join 4 29987 case30lrlrlrrllrrlrllllrl case30lrlrlrrllrrlrllllrr

theorem case30lrlrlrrllrrlrllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 9868) 20 5937) :=
  EmptyBox.join 3 11693 case30lrlrlrrllrrlrlllll case30lrlrlrrllrrlrllllr

theorem case30lrlrlrrllrrlrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 9868) :=
  EmptyBox.join 20 5937 case30lrlrlrrllrrlrllll case30lrlrlrrllrrlrlllr

theorem case30lrlrlrrllrrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) :=
  EmptyBox.join 20 9868 case30lrlrlrrllrrlrlll case30lrlrlrrllrrlrllr

theorem case30lrlrlrrllrrlrlrlrllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) 4 29416) 5 20844) 29 34338) 2 8569) 1 25887) :=
  EmptyBox.join 4 28008 case30lrlrlrrllrrlrlrlrllrrll case30lrlrlrrllrrlrlrlrllrrlr

theorem case30lrlrlrrllrrlrlrlrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) 4 29416) 5 20844) 29 34338) 2 8569) :=
  EmptyBox.join 1 25887 case30lrlrlrrllrrlrlrlrllrrl case30lrlrlrrllrrlrlrlrllrrr

theorem case30lrlrlrrllrrlrlrlrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) 4 29416) 5 20844) 29 34338) :=
  EmptyBox.join 2 8569 case30lrlrlrrllrrlrlrlrllrl case30lrlrlrrllrrlrlrlrllrr

theorem case30lrlrlrrllrrlrlrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) 4 29416) 5 20844) :=
  EmptyBox.join 29 34338 case30lrlrlrrllrrlrlrlrlll case30lrlrlrrllrrlrlrlrllr

theorem case30lrlrlrrllrrlrlrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) 4 29416) 5 20844) :=
  EmptyBox.join 29 34509 case30lrlrlrrllrrlrlrlrlrl case30lrlrlrrllrrlrlrlrlrr

theorem case30lrlrlrrllrrlrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) 4 29416) :=
  EmptyBox.join 5 20844 case30lrlrlrrllrrlrlrlrll case30lrlrlrrllrrlrlrlrlr

theorem case30lrlrlrrllrrlrlrlrrlrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) 4 29416) 1 26453) 5 20844) 20 4226) 2 7931) 4 30824) :=
  EmptyBox.join 5 21910 case30lrlrlrrllrrlrlrlrrlrrrrl case30lrlrlrrllrrlrlrlrrlrrrrr

theorem case30lrlrlrrllrrlrlrlrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) 4 29416) 1 26453) 5 20844) 20 4226) 2 7931) :=
  EmptyBox.join 4 30824 case30lrlrlrrllrrlrlrlrrlrrrl case30lrlrlrrllrrlrlrlrrlrrrr

theorem case30lrlrlrrllrrlrlrlrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) 4 29416) 1 26453) 5 20844) 20 4226) :=
  EmptyBox.join 2 7931 case30lrlrlrrllrrlrlrlrrlrrl case30lrlrlrrllrrlrlrlrrlrrr

theorem case30lrlrlrrllrrlrlrlrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) 4 29416) 1 26453) 5 20844) :=
  EmptyBox.join 20 4226 case30lrlrlrrllrrlrlrlrrlrl case30lrlrlrrllrrlrlrlrrlrr

theorem case30lrlrlrrllrrlrlrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) 4 29416) 1 26453) :=
  EmptyBox.join 5 20844 case30lrlrlrrllrrlrlrlrrll case30lrlrlrrllrrlrlrlrrlr

theorem case30lrlrlrrllrrlrlrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) 4 29416) :=
  EmptyBox.join 1 26453 case30lrlrlrrllrrlrlrlrrl case30lrlrlrrllrrlrlrlrrr

theorem case30lrlrlrrllrrlrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) 20 3089) :=
  EmptyBox.join 4 29416 case30lrlrlrrllrrlrlrlrl case30lrlrlrrllrrlrlrlrr

theorem case30lrlrlrrllrrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) :=
  EmptyBox.join 20 3089 case30lrlrlrrllrrlrlrll case30lrlrlrrllrrlrlrlr

theorem case30lrlrlrrllrrlrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) 20 6498) :=
  EmptyBox.join 4 29416 case30lrlrlrrllrrlrlrrl case30lrlrlrrllrrlrlrrr

theorem case30lrlrlrrllrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 3 13599) :=
  EmptyBox.join 20 6498 case30lrlrlrrllrrlrlrl case30lrlrlrrllrrlrlrr

theorem case30lrlrlrrllrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) :=
  EmptyBox.join 3 13599 case30lrlrlrrllrrlrll case30lrlrlrrllrrlrlr

theorem case30lrlrlrrllrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) 20 5148) :=
  EmptyBox.join 3 12284 case30lrlrlrrllrrlrrrl case30lrlrlrrllrrlrrrr

theorem case30lrlrlrrllrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) 5 23383) :=
  EmptyBox.join 20 5148 case30lrlrlrrllrrlrrl case30lrlrlrrllrrlrrr

theorem case30lrlrlrrllrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) 2 7279) :=
  EmptyBox.join 5 23383 case30lrlrlrrllrrlrl case30lrlrlrrllrrlrr

theorem case30lrlrlrrllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) 5 28719) :=
  EmptyBox.join 2 7279 case30lrlrlrrllrrll case30lrlrlrrllrrlr

theorem case30lrlrlrrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) 4 26988) :=
  EmptyBox.join 5 28719 case30lrlrlrrllrrl case30lrlrlrrllrrr

theorem case30lrlrlrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9752) :=
  EmptyBox.join 4 26988 case30lrlrlrrllrl case30lrlrlrrllrr

theorem case30lrlrlrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) :=
  EmptyBox.join 3 9752 case30lrlrlrrlll case30lrlrlrrllr

theorem case30lrlrlrrlrrllrllrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) 20 8928) 5 24785) 4 26988) 3 13365) 5 22888) 3 11083) 2 7279) 4 29416) 1 26487) 20 5393) :=
  EmptyBox.join 4 30824 case30lrlrlrrlrrllrllrrrlrl case30lrlrlrrlrrllrllrrrlrr

theorem case30lrlrlrrlrrllrllrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) 20 8928) 5 24785) 4 26988) 3 13365) 5 22888) 3 11083) 2 7279) 4 29416) 1 26487) :=
  EmptyBox.join 20 5393 case30lrlrlrrlrrllrllrrrll case30lrlrlrrlrrllrllrrrlr

theorem case30lrlrlrrlrrllrllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) 20 8928) 5 24785) 4 26988) 3 13365) 5 22888) 3 11083) 2 7279) 4 29416) :=
  EmptyBox.join 1 26487 case30lrlrlrrlrrllrllrrrl case30lrlrlrrlrrllrllrrrr

theorem case30lrlrlrrlrrllrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) 20 8928) 5 24785) 4 26988) 3 13365) 5 22888) 3 11083) 2 7279) :=
  EmptyBox.join 4 29416 case30lrlrlrrlrrllrllrrl case30lrlrlrrlrrllrllrrr

theorem case30lrlrlrrlrrllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) 20 8928) 5 24785) 4 26988) 3 13365) 5 22888) 3 11083) :=
  EmptyBox.join 2 7279 case30lrlrlrrlrrllrllrl case30lrlrlrrlrrllrllrr

theorem case30lrlrlrrlrrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) 20 8928) 5 24785) 4 26988) 3 13365) 5 22888) :=
  EmptyBox.join 3 11083 case30lrlrlrrlrrllrlll case30lrlrlrrlrrllrllr

theorem case30lrlrlrrlrrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) 20 8928) 5 24785) 4 26988) 3 13365) :=
  EmptyBox.join 5 22888 case30lrlrlrrlrrllrll case30lrlrlrrlrrllrlr

theorem case30lrlrlrrlrrllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) 20 8928) 5 24785) 4 26988) 3 13365) 2 7279) :=
  EmptyBox.join 4 29416 case30lrlrlrrlrrllrrrl case30lrlrlrrlrrllrrrr

theorem case30lrlrlrrlrrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) 20 8928) 5 24785) 4 26988) 3 13365) :=
  EmptyBox.join 2 7279 case30lrlrlrrlrrllrrl case30lrlrlrrlrrllrrr

theorem case30lrlrlrrlrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) 20 8928) 5 24785) 4 26988) :=
  EmptyBox.join 3 13365 case30lrlrlrrlrrllrl case30lrlrlrrlrrllrr

theorem case30lrlrlrrlrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) 20 8928) 5 24785) :=
  EmptyBox.join 4 26988 case30lrlrlrrlrrlll case30lrlrlrrlrrllr

theorem case30lrlrlrrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) 20 8928) :=
  EmptyBox.join 5 24785 case30lrlrlrrlrrll case30lrlrlrrlrrlr

theorem case30lrlrlrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) 3 9294) :=
  EmptyBox.join 20 8928 case30lrlrlrrlrrl case30lrlrlrrlrrr

theorem case30lrlrlrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) 29 45115) :=
  EmptyBox.join 3 9294 case30lrlrlrrlrl case30lrlrlrrlrr

theorem case30lrlrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) 20 13921) :=
  EmptyBox.join 29 45115 case30lrlrlrrll case30lrlrlrrlr

theorem case30lrlrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) 29 28930) :=
  EmptyBox.join 20 13921 case30lrlrlrrl case30lrlrlrrr

theorem case30lrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) 2 4208) :=
  EmptyBox.join 29 28930 case30lrlrlrl case30lrlrlrr

theorem case30lrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) 29 67466) :=
  EmptyBox.join 2 4208 case30lrlrll case30lrlrlr

theorem case30lrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 5 19005) :=
  EmptyBox.join 29 67466 case30lrlrl case30lrlrr

theorem case30lrl : EmptyBox (config 8 30) (setHi (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) :=
  EmptyBox.join 5 19005 case30lrll case30lrlr

theorem case30lrrlllrlrlllrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 12393) 5 13731) 3 13493) 4 21433) 5 15946) 2 10717) 5 17231) :=
  EmptyBox.join 1 23265 case30lrrlllrlrlllrrlrrrl case30lrrlllrlrlllrrlrrrr

theorem case30lrrlllrlrlllrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 12393) 5 13731) 3 13493) 4 21433) 5 15946) 2 10717) :=
  EmptyBox.join 5 17231 case30lrrlllrlrlllrrlrrl case30lrrlllrlrlllrrlrrr

theorem case30lrrlllrlrlllrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 12393) 5 13731) 3 13493) 4 21433) 5 15946) :=
  EmptyBox.join 2 10717 case30lrrlllrlrlllrrlrl case30lrrlllrlrlllrrlrr

theorem case30lrrlllrlrlllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 12393) 5 13731) 3 13493) 4 21433) :=
  EmptyBox.join 5 15946 case30lrrlllrlrlllrrll case30lrrlllrlrlllrrlr

theorem case30lrrlllrlrlllrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 12393) 5 13731) 3 13493) 4 21433) 2 10717) 5 16397) :=
  EmptyBox.join 4 22841 case30lrrlllrlrlllrrrlrl case30lrrlllrlrlllrrrlrr

theorem case30lrrlllrlrlllrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 12393) 5 13731) 3 13493) 4 21433) 2 10717) :=
  EmptyBox.join 5 16397 case30lrrlllrlrlllrrrll case30lrrlllrlrlllrrrlr

theorem case30lrrlllrlrlllrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 12393) 5 13731) 3 13493) 4 21433) 2 10717) 4 22841) :=
  EmptyBox.join 1 23265 case30lrrlllrlrlllrrrrll case30lrrlllrlrlllrrrrlr

theorem case30lrrlllrlrlllrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 12393) 5 13731) 3 13493) 4 21433) 2 10717) :=
  EmptyBox.join 4 22841 case30lrrlllrlrlllrrrrl case30lrrlllrlrlllrrrrr

theorem case30lrrlllrlrlllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 12393) 5 13731) 3 13493) 4 21433) :=
  EmptyBox.join 2 10717 case30lrrlllrlrlllrrrl case30lrrlllrlrlllrrrr

theorem case30lrrlllrlrlllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 12393) 5 13731) 3 13493) :=
  EmptyBox.join 4 21433 case30lrrlllrlrlllrrl case30lrrlllrlrlllrrr

theorem case30lrrlllrlrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 12393) 5 13731) :=
  EmptyBox.join 3 13493 case30lrrlllrlrlllrl case30lrrlllrlrlllrr

theorem case30lrrlllrlrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 12393) :=
  EmptyBox.join 5 13731 case30lrrlllrlrllll case30lrrlllrlrlllr

theorem case30lrrlllrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) :=
  EmptyBox.join 2 12393 case30lrrlllrlrlll case30lrrlllrlrllr

theorem case30lrrlllrlrlrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 14118) 5 10396) 4 28138) 2 11441) :=
  EmptyBox.join 3 13493 case30lrrlllrlrlrlrlll case30lrrlllrlrlrlrllr

theorem case30lrrlllrlrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 14118) 5 10396) 4 28138) :=
  EmptyBox.join 2 11441 case30lrrlllrlrlrlrll case30lrrlllrlrlrlrlr

theorem case30lrrlllrlrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 14118) 5 10396) :=
  EmptyBox.join 4 28138 case30lrrlllrlrlrlrl case30lrrlllrlrlrlrr

theorem case30lrrlllrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) 2 14118) :=
  EmptyBox.join 5 10396 case30lrrlllrlrlrll case30lrrlllrlrlrlr

theorem case30lrrlllrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) 4 24785) :=
  EmptyBox.join 2 14118 case30lrrlllrlrlrl case30lrrlllrlrlrr

theorem case30lrrlllrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) 28 92877) :=
  EmptyBox.join 4 24785 case30lrrlllrlrll case30lrrlllrlrlr

theorem case30lrrlllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 5 6448) :=
  EmptyBox.join 28 92877 case30lrrlllrlrl case30lrrlllrlrr

theorem case30lrrlllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) :=
  EmptyBox.join 5 6448 case30lrrlllrll case30lrrlllrlr

theorem case30lrrlllrrllrlllrrrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 5 13628) 3 11812) 3 14464) 2 12393) 28 76690) 5 15886) 29 45979) :=
  EmptyBox.join 2 10717 case30lrrlllrrllrlllrrrllrll case30lrrlllrrllrlllrrrllrlr

theorem case30lrrlllrrllrlllrrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 5 13628) 3 11812) 3 14464) 2 12393) 28 76690) 5 15886) :=
  EmptyBox.join 29 45979 case30lrrlllrrllrlllrrrllrl case30lrrlllrrllrlllrrrllrr

theorem case30lrrlllrrllrlllrrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 5 13628) 3 11812) 3 14464) 2 12393) 28 76690) :=
  EmptyBox.join 5 15886 case30lrrlllrrllrlllrrrlll case30lrrlllrrllrlllrrrllr

theorem case30lrrlllrrllrlllrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 5 13628) 3 11812) 3 14464) 2 12393) :=
  EmptyBox.join 28 76690 case30lrrlllrrllrlllrrrll case30lrrlllrrllrlllrrrlr

theorem case30lrrlllrrllrlllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 5 13628) 3 11812) 3 14464) :=
  EmptyBox.join 2 12393 case30lrrlllrrllrlllrrrl case30lrrlllrrllrlllrrrr

theorem case30lrrlllrrllrlllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 5 13628) 3 11812) :=
  EmptyBox.join 3 14464 case30lrrlllrrllrlllrrl case30lrrlllrrllrlllrrr

theorem case30lrrlllrrllrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 5 13628) :=
  EmptyBox.join 3 11812 case30lrrlllrrllrlllrl case30lrrlllrrllrlllrr

theorem case30lrrlllrrllrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) :=
  EmptyBox.join 5 13628 case30lrrlllrrllrllll case30lrrlllrrllrlllr

theorem case30lrrlllrrllrllrlrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 2 12393) 3 13493) 5 11117) 2 10717) 29 45979) 5 15692) :=
  EmptyBox.join 4 22841 case30lrrlllrrllrllrlrrllrl case30lrrlllrrllrllrlrrllrr

theorem case30lrrlllrrllrllrlrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 2 12393) 3 13493) 5 11117) 2 10717) 29 45979) :=
  EmptyBox.join 5 15692 case30lrrlllrrllrllrlrrlll case30lrrlllrrllrllrlrrllr

theorem case30lrrlllrrllrllrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 2 12393) 3 13493) 5 11117) 2 10717) :=
  EmptyBox.join 29 45979 case30lrrlllrrllrllrlrrll case30lrrlllrrllrllrlrrlr

theorem case30lrrlllrrllrllrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 2 12393) 3 13493) 5 11117) :=
  EmptyBox.join 2 10717 case30lrrlllrrllrllrlrrl case30lrrlllrrllrllrlrrr

theorem case30lrrlllrrllrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 2 12393) 3 13493) :=
  EmptyBox.join 5 11117 case30lrrlllrrllrllrlrl case30lrrlllrrllrllrlrr

theorem case30lrrlllrrllrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) 2 12393) :=
  EmptyBox.join 3 13493 case30lrrlllrrllrllrll case30lrrlllrrllrllrlr

theorem case30lrrlllrrllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) 4 21433) :=
  EmptyBox.join 2 12393 case30lrrlllrrllrllrl case30lrrlllrrllrllrr

theorem case30lrrlllrrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 20 7982) :=
  EmptyBox.join 4 21433 case30lrrlllrrllrlll case30lrrlllrrllrllr

theorem case30lrrlllrrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) :=
  EmptyBox.join 20 7982 case30lrrlllrrllrll case30lrrlllrrllrlr

theorem case30lrrlllrrllrrlllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 28 93071) 4 21433) 20 7541) 5 13628) 3 11767) 2 12393) :=
  EmptyBox.join 3 14445 case30lrrlllrrllrrlllrrll case30lrrlllrrllrrlllrrlr

theorem case30lrrlllrrllrrlllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 28 93071) 4 21433) 20 7541) 5 13628) 3 11767) :=
  EmptyBox.join 2 12393 case30lrrlllrrllrrlllrrl case30lrrlllrrllrrlllrrr

theorem case30lrrlllrrllrrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 28 93071) 4 21433) 20 7541) 5 13628) :=
  EmptyBox.join 3 11767 case30lrrlllrrllrrlllrl case30lrrlllrrllrrlllrr

theorem case30lrrlllrrllrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 28 93071) 4 21433) 20 7541) :=
  EmptyBox.join 5 13628 case30lrrlllrrllrrllll case30lrrlllrrllrrlllr

theorem case30lrrlllrrllrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 28 93071) 4 21433) :=
  EmptyBox.join 20 7541 case30lrrlllrrllrrlll case30lrrlllrrllrrllr

theorem case30lrrlllrrllrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 28 93071) 4 21433) 20 8072) 3 13493) :=
  EmptyBox.join 5 10606 case30lrrlllrrllrrlrlrl case30lrrlllrrllrrlrlrr

theorem case30lrrlllrrllrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 28 93071) 4 21433) 20 8072) :=
  EmptyBox.join 3 13493 case30lrrlllrrllrrlrll case30lrrlllrrllrrlrlr

theorem case30lrrlllrrllrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 28 93071) 4 21433) :=
  EmptyBox.join 20 8072 case30lrrlllrrllrrlrl case30lrrlllrrllrrlrr

theorem case30lrrlllrrllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) 28 93071) :=
  EmptyBox.join 4 21433 case30lrrlllrrllrrll case30lrrlllrrllrrlr

theorem case30lrrlllrrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) 1 25456) :=
  EmptyBox.join 28 93071 case30lrrlllrrllrrl case30lrrlllrrllrrr

theorem case30lrrlllrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) 5 6202) :=
  EmptyBox.join 1 25456 case30lrrlllrrllrl case30lrrlllrrllrr

theorem case30lrrlllrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 29 56276) :=
  EmptyBox.join 5 6202 case30lrrlllrrlll case30lrrlllrrllr

theorem case30lrrlllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) :=
  EmptyBox.join 29 56276 case30lrrlllrrll case30lrrlllrrlr

theorem case30lrrlllrrrllllllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 4 28138) 29 68057) 28 70570) 29 50927) 2 14198) 1 25764) 3 13493) 20 7624) 2 11475) 5 13300) :=
  EmptyBox.join 2 10331 case30lrrlllrrrllllllrllrl case30lrrlllrrrllllllrllrr

theorem case30lrrlllrrrllllllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 4 28138) 29 68057) 28 70570) 29 50927) 2 14198) 1 25764) 3 13493) 20 7624) 2 11475) :=
  EmptyBox.join 5 13300 case30lrrlllrrrllllllrlll case30lrrlllrrrllllllrllr

theorem case30lrrlllrrrllllllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 4 28138) 29 68057) 28 70570) 29 50927) 2 14198) 1 25764) 3 13493) 20 7624) :=
  EmptyBox.join 2 11475 case30lrrlllrrrllllllrll case30lrrlllrrrllllllrlr

theorem case30lrrlllrrrllllllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 4 28138) 29 68057) 28 70570) 29 50927) 2 14198) 1 25764) 3 13493) :=
  EmptyBox.join 20 7624 case30lrrlllrrrllllllrl case30lrrlllrrrllllllrr

theorem case30lrrlllrrrllllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 4 28138) 29 68057) 28 70570) 29 50927) 2 14198) 1 25764) :=
  EmptyBox.join 3 13493 case30lrrlllrrrlllllll case30lrrlllrrrllllllr

theorem case30lrrlllrrrlllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 4 28138) 29 68057) 28 70570) 29 50927) 2 14198) :=
  EmptyBox.join 1 25764 case30lrrlllrrrllllll case30lrrlllrrrlllllr

theorem case30lrrlllrrrllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 4 28138) 29 68057) 28 70570) 29 50927) :=
  EmptyBox.join 2 14198 case30lrrlllrrrlllll case30lrrlllrrrllllr

theorem case30lrrlllrrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 4 28138) 29 68057) 28 70570) :=
  EmptyBox.join 29 50927 case30lrrlllrrrllll case30lrrlllrrrlllr

theorem case30lrrlllrrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 4 28138) 29 68057) :=
  EmptyBox.join 28 70570 case30lrrlllrrrlll case30lrrlllrrrllr

theorem case30lrrlllrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) 4 28138) :=
  EmptyBox.join 29 68057 case30lrrlllrrrll case30lrrlllrrrlr

theorem case30lrrlllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) 4 24785) :=
  EmptyBox.join 4 28138 case30lrrlllrrrl case30lrrlllrrrr

theorem case30lrrlllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) 29 38523) :=
  EmptyBox.join 4 24785 case30lrrlllrrl case30lrrlllrrr

theorem case30lrrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) 3 9501) :=
  EmptyBox.join 29 38523 case30lrrlllrl case30lrrlllrr

theorem case30lrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 20 11162) :=
  EmptyBox.join 3 9501 case30lrrllll case30lrrlllr

theorem case30lrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) :=
  EmptyBox.join 20 11162 case30lrrlll case30lrrllr

theorem case30lrrlrlllrllrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) 4 23635) 3 14366) :=
  EmptyBox.join 5 21578 case30lrrlrlllrllrlllrl case30lrrlrlllrllrlllrr

theorem case30lrrlrlllrllrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) 4 23635) :=
  EmptyBox.join 3 14366 case30lrrlrlllrllrllll case30lrrlrlllrllrlllr

theorem case30lrrlrlllrllrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) 4 23635) 2 11661) 3 15031) :=
  EmptyBox.join 4 25043 case30lrrlrlllrllrllrlrl case30lrrlrlllrllrllrlrr

theorem case30lrrlrlllrllrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) 4 23635) 2 11661) :=
  EmptyBox.join 3 15031 case30lrrlrlllrllrllrll case30lrrlrlllrllrllrlr

theorem case30lrrlrlllrllrllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) 4 23635) 2 11661) 3 15031) :=
  EmptyBox.join 5 21467 case30lrrlrlllrllrllrrrl case30lrrlrlllrllrllrrrr

theorem case30lrrlrlllrllrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) 4 23635) 2 11661) :=
  EmptyBox.join 3 15031 case30lrrlrlllrllrllrrl case30lrrlrlllrllrllrrr

theorem case30lrrlrlllrllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) 4 23635) :=
  EmptyBox.join 2 11661 case30lrrlrlllrllrllrl case30lrrlrlllrllrllrr

theorem case30lrrlrlllrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) :=
  EmptyBox.join 4 23635 case30lrrlrlllrllrlll case30lrrlrlllrllrllr

theorem case30lrrlrlllrllrlrrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) 3 14610) 2 11661) 3 15639) 1 23265) 4 23635) :=
  EmptyBox.join 5 25580 case30lrrlrlllrllrlrrrrlrl case30lrrlrlllrllrlrrrrlrr

theorem case30lrrlrlllrllrlrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) 3 14610) 2 11661) 3 15639) 1 23265) :=
  EmptyBox.join 4 23635 case30lrrlrlllrllrlrrrrll case30lrrlrlllrllrlrrrrlr

theorem case30lrrlrlllrllrlrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) 3 14610) 2 11661) 3 15639) :=
  EmptyBox.join 1 23265 case30lrrlrlllrllrlrrrrl case30lrrlrlllrllrlrrrrr

theorem case30lrrlrlllrllrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) 3 14610) 2 11661) :=
  EmptyBox.join 3 15639 case30lrrlrlllrllrlrrrl case30lrrlrlllrllrlrrrr

theorem case30lrrlrlllrllrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) 3 14610) :=
  EmptyBox.join 2 11661 case30lrrlrlllrllrlrrl case30lrrlrlllrllrlrrr

theorem case30lrrlrlllrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) 5 23635) :=
  EmptyBox.join 3 14610 case30lrrlrlllrllrlrl case30lrrlrlllrllrlrr

theorem case30lrrlrlllrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) 20 10396) :=
  EmptyBox.join 5 23635 case30lrrlrlllrllrll case30lrrlrlllrllrlr

theorem case30lrrlrlllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 3 13162) :=
  EmptyBox.join 20 10396 case30lrrlrlllrllrl case30lrrlrlllrllrr

theorem case30lrrlrlllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) :=
  EmptyBox.join 3 13162 case30lrrlrlllrlll case30lrrlrlllrllr

theorem case30lrrlrlllrlrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 20 10916) :=
  EmptyBox.join 2 11273 case30lrrlrlllrlrllll case30lrrlrlllrlrlllr

theorem case30lrrlrlllrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) :=
  EmptyBox.join 20 10916 case30lrrlrlllrlrlll case30lrrlrlllrlrllr

theorem case30lrrlrlllrlrlrllllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) 5 23635) 2 11661) 5 21690) :=
  EmptyBox.join 3 15527 case30lrrlrlllrlrlrllllrl case30lrrlrlllrlrlrllllrr

theorem case30lrrlrlllrlrlrllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) 5 23635) 2 11661) :=
  EmptyBox.join 5 21690 case30lrrlrlllrlrlrlllll case30lrrlrlllrlrlrllllr

theorem case30lrrlrlllrlrlrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) 5 23635) :=
  EmptyBox.join 2 11661 case30lrrlrlllrlrlrllll case30lrrlrlllrlrlrlllr

theorem case30lrrlrlllrlrlrllrlrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) 5 23635) 2 11661) 20 4451) 29 14204) 3 15527) 29 25344) :=
  EmptyBox.join 4 28008 case30lrrlrlllrlrlrllrlrrrrl case30lrrlrlllrlrlrllrlrrrrr

theorem case30lrrlrlllrlrlrllrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) 5 23635) 2 11661) 20 4451) 29 14204) 3 15527) :=
  EmptyBox.join 29 25344 case30lrrlrlllrlrlrllrlrrrl case30lrrlrlllrlrlrllrlrrrr

theorem case30lrrlrlllrlrlrllrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) 5 23635) 2 11661) 20 4451) 29 14204) :=
  EmptyBox.join 3 15527 case30lrrlrlllrlrlrllrlrrl case30lrrlrlllrlrlrllrlrrr

theorem case30lrrlrlllrlrlrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) 5 23635) 2 11661) 20 4451) :=
  EmptyBox.join 29 14204 case30lrrlrlllrlrlrllrlrl case30lrrlrlllrlrlrllrlrr

theorem case30lrrlrlllrlrlrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) 5 23635) 2 11661) :=
  EmptyBox.join 20 4451 case30lrrlrlllrlrlrllrll case30lrrlrlllrlrlrllrlr

theorem case30lrrlrlllrlrlrllrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) 5 23635) 2 11661) 3 15527) 4 28008) :=
  EmptyBox.join 5 25580 case30lrrlrlllrlrlrllrrrll case30lrrlrlllrlrlrllrrrlr

theorem case30lrrlrlllrlrlrllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) 5 23635) 2 11661) 3 15527) :=
  EmptyBox.join 4 28008 case30lrrlrlllrlrlrllrrrl case30lrrlrlllrlrlrllrrrr

theorem case30lrrlrlllrlrlrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) 5 23635) 2 11661) :=
  EmptyBox.join 3 15527 case30lrrlrlllrlrlrllrrl case30lrrlrlllrlrlrllrrr

theorem case30lrrlrlllrlrlrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) 5 23635) :=
  EmptyBox.join 2 11661 case30lrrlrlllrlrlrllrl case30lrrlrlllrlrlrllrr

theorem case30lrrlrlllrlrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 11289) :=
  EmptyBox.join 5 23635 case30lrrlrlllrlrlrlll case30lrrlrlllrlrlrllr

theorem case30lrrlrlllrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) :=
  EmptyBox.join 20 11289 case30lrrlrlllrlrlrll case30lrrlrlllrlrlrlr

theorem case30lrrlrlllrlrlrrlllrrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 12193) 28 63609) 2 11661) 29 20455) 29 28616) 4 30824) 5 23635) 20 3975) 3 15527) :=
  EmptyBox.join 2 10755 case30lrrlrlllrlrlrrlllrrlrrll case30lrrlrlllrlrlrrlllrrlrrlr

theorem case30lrrlrlllrlrlrrlllrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 12193) 28 63609) 2 11661) 29 20455) 29 28616) 4 30824) 5 23635) 20 3975) :=
  EmptyBox.join 3 15527 case30lrrlrlllrlrlrrlllrrlrrl case30lrrlrlllrlrlrrlllrrlrrr

theorem case30lrrlrlllrlrlrrlllrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 12193) 28 63609) 2 11661) 29 20455) 29 28616) 4 30824) 5 23635) :=
  EmptyBox.join 20 3975 case30lrrlrlllrlrlrrlllrrlrl case30lrrlrlllrlrlrrlllrrlrr

theorem case30lrrlrlllrlrlrrlllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 12193) 28 63609) 2 11661) 29 20455) 29 28616) 4 30824) :=
  EmptyBox.join 5 23635 case30lrrlrlllrlrlrrlllrrll case30lrrlrlllrlrlrrlllrrlr

theorem case30lrrlrlllrlrlrrlllrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 12193) 28 63609) 2 11661) 29 20455) 29 28616) 4 30824) 5 23635) 29 31549) :=
  EmptyBox.join 2 10755 case30lrrlrlllrlrlrrlllrrrrrl case30lrrlrlllrlrlrrlllrrrrrr

theorem case30lrrlrlllrlrlrrlllrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 12193) 28 63609) 2 11661) 29 20455) 29 28616) 4 30824) 5 23635) :=
  EmptyBox.join 29 31549 case30lrrlrlllrlrlrrlllrrrrl case30lrrlrlllrlrlrrlllrrrrr

theorem case30lrrlrlllrlrlrrlllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 12193) 28 63609) 2 11661) 29 20455) 29 28616) 4 30824) :=
  EmptyBox.join 5 23635 case30lrrlrlllrlrlrrlllrrrl case30lrrlrlllrlrlrrlllrrrr

theorem case30lrrlrlllrlrlrrlllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 12193) 28 63609) 2 11661) 29 20455) 29 28616) :=
  EmptyBox.join 4 30824 case30lrrlrlllrlrlrrlllrrl case30lrrlrlllrlrlrrlllrrr

theorem case30lrrlrlllrlrlrrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 12193) 28 63609) 2 11661) 29 20455) :=
  EmptyBox.join 29 28616 case30lrrlrlllrlrlrrlllrl case30lrrlrlllrlrlrrlllrr

theorem case30lrrlrlllrlrlrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 12193) 28 63609) 2 11661) :=
  EmptyBox.join 29 20455 case30lrrlrlllrlrlrrllll case30lrrlrlllrlrlrrlllr

theorem case30lrrlrlllrlrlrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 12193) 28 63609) :=
  EmptyBox.join 2 11661 case30lrrlrlllrlrlrrlll case30lrrlrlllrlrlrrllr

theorem case30lrrlrlllrlrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) 20 12193) :=
  EmptyBox.join 28 63609 case30lrrlrlllrlrlrrll case30lrrlrlllrlrlrrlr

theorem case30lrrlrlllrlrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) 4 29416) :=
  EmptyBox.join 20 12193 case30lrrlrlllrlrlrrl case30lrrlrlllrlrlrrr

theorem case30lrrlrlllrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) 3 14343) :=
  EmptyBox.join 4 29416 case30lrrlrlllrlrlrl case30lrrlrlllrlrlrr

theorem case30lrrlrlllrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) 1 26755) :=
  EmptyBox.join 3 14343 case30lrrlrlllrlrll case30lrrlrlllrlrlr

theorem case30lrrlrlllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 4 26988) :=
  EmptyBox.join 1 26755 case30lrrlrlllrlrl case30lrrlrlllrlrr

theorem case30lrrlrlllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) :=
  EmptyBox.join 4 26988 case30lrrlrlllrll case30lrrlrlllrlr

theorem case30lrrlrlllrrlrrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 4 25704) 3 14643) 28 65368) :=
  EmptyBox.join 5 30340 case30lrrlrlllrrlrrlrrll case30lrrlrlllrrlrrlrrlr

theorem case30lrrlrlllrrlrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 4 25704) 3 14643) :=
  EmptyBox.join 28 65368 case30lrrlrlllrrlrrlrrl case30lrrlrlllrrlrrlrrr

theorem case30lrrlrlllrrlrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 4 25704) :=
  EmptyBox.join 3 14643 case30lrrlrlllrrlrrlrl case30lrrlrlllrrlrrlrr

theorem case30lrrlrlllrrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) :=
  EmptyBox.join 4 25704 case30lrrlrlllrrlrrll case30lrrlrlllrrlrrlr

theorem case30lrrlrlllrrlrrrlrrrrlrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 23017) 20 5368) 4 28673) 3 14500) 1 24546) 4 30393) 3 15593) 5 30398) 2 10755) 20 10212) :=
  EmptyBox.join 4 31390 case30lrrlrlllrrlrrrlrrrrlrllrll case30lrrlrlllrrlrrrlrrrrlrllrlr

theorem case30lrrlrlllrrlrrrlrrrrlrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 23017) 20 5368) 4 28673) 3 14500) 1 24546) 4 30393) 3 15593) 5 30398) 2 10755) :=
  EmptyBox.join 20 10212 case30lrrlrlllrrlrrrlrrrrlrllrl case30lrrlrlllrrlrrrlrrrrlrllrr

theorem case30lrrlrlllrrlrrrlrrrrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 23017) 20 5368) 4 28673) 3 14500) 1 24546) 4 30393) 3 15593) 5 30398) :=
  EmptyBox.join 2 10755 case30lrrlrlllrrlrrrlrrrrlrlll case30lrrlrlllrrlrrrlrrrrlrllr

theorem case30lrrlrlllrrlrrrlrrrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 23017) 20 5368) 4 28673) 3 14500) 1 24546) 4 30393) 3 15593) :=
  EmptyBox.join 5 30398 case30lrrlrlllrrlrrrlrrrrlrll case30lrrlrlllrrlrrrlrrrrlrlr

theorem case30lrrlrlllrrlrrrlrrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 23017) 20 5368) 4 28673) 3 14500) 1 24546) 4 30393) :=
  EmptyBox.join 3 15593 case30lrrlrlllrrlrrrlrrrrlrl case30lrrlrlllrrlrrrlrrrrlrr

theorem case30lrrlrlllrrlrrrlrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 23017) 20 5368) 4 28673) 3 14500) 1 24546) :=
  EmptyBox.join 4 30393 case30lrrlrlllrrlrrrlrrrrll case30lrrlrlllrrlrrrlrrrrlr

theorem case30lrrlrlllrrlrrrlrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 23017) 20 5368) 4 28673) 3 14500) :=
  EmptyBox.join 1 24546 case30lrrlrlllrrlrrrlrrrrl case30lrrlrlllrrlrrrlrrrrr

theorem case30lrrlrlllrrlrrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 23017) 20 5368) 4 28673) :=
  EmptyBox.join 3 14500 case30lrrlrlllrrlrrrlrrrl case30lrrlrlllrrlrrrlrrrr

theorem case30lrrlrlllrrlrrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 23017) 20 5368) :=
  EmptyBox.join 4 28673 case30lrrlrlllrrlrrrlrrl case30lrrlrlllrrlrrrlrrr

theorem case30lrrlrlllrrlrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 23017) :=
  EmptyBox.join 20 5368 case30lrrlrlllrrlrrrlrl case30lrrlrlllrrlrrrlrr

theorem case30lrrlrlllrrlrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) :=
  EmptyBox.join 4 23017 case30lrrlrlllrrlrrrll case30lrrlrlllrrlrrrlr

theorem case30lrrlrlllrrlrrrrrlrlllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 1 24085) 4 30195) 28 54600) 5 28932) :=
  EmptyBox.join 2 12568 case30lrrlrlllrrlrrrrrlrllllll case30lrrlrlllrrlrrrrrlrlllllr

theorem case30lrrlrlllrrlrrrrrlrllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 1 24085) 4 30195) 28 54600) :=
  EmptyBox.join 5 28932 case30lrrlrlllrrlrrrrrlrlllll case30lrrlrlllrrlrrrrrlrllllr

theorem case30lrrlrlllrrlrrrrrlrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 1 24085) 4 30195) :=
  EmptyBox.join 28 54600 case30lrrlrlllrrlrrrrrlrllll case30lrrlrlllrrlrrrrrlrlllr

theorem case30lrrlrlllrrlrrrrrlrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 1 24085) 4 30195) 28 50467) :=
  EmptyBox.join 4 31276 case30lrrlrlllrrlrrrrrlrllrll case30lrrlrlllrrlrrrrrlrllrlr

theorem case30lrrlrlllrrlrrrrrlrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 1 24085) 4 30195) :=
  EmptyBox.join 28 50467 case30lrrlrlllrrlrrrrrlrllrl case30lrrlrlllrrlrrrrrlrllrr

theorem case30lrrlrlllrrlrrrrrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 1 24085) :=
  EmptyBox.join 4 30195 case30lrrlrlllrrlrrrrrlrlll case30lrrlrlllrrlrrrrrlrllr

theorem case30lrrlrlllrrlrrrrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) :=
  EmptyBox.join 1 24085 case30lrrlrlllrrlrrrrrlrll case30lrrlrlllrrlrrrrrlrlr

theorem case30lrrlrlllrrlrrrrrlrrrrlrrrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 20 5182) 4 30340) 28 47103) 2 12568) 28 25444) 19 6339) 1 20139) 19 9240) 4 31360) 3 15763) :=
  EmptyBox.join 4 31951 case30lrrlrlllrrlrrrrrlrrrrlrrrllrrl case30lrrlrlllrrlrrrrrlrrrrlrrrllrrr

theorem case30lrrlrlllrrlrrrrrlrrrrlrrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 20 5182) 4 30340) 28 47103) 2 12568) 28 25444) 19 6339) 1 20139) 19 9240) 4 31360) :=
  EmptyBox.join 3 15763 case30lrrlrlllrrlrrrrrlrrrrlrrrllrl case30lrrlrlllrrlrrrrrlrrrrlrrrllrr

theorem case30lrrlrlllrrlrrrrrlrrrrlrrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 20 5182) 4 30340) 28 47103) 2 12568) 28 25444) 19 6339) 1 20139) 19 9240) :=
  EmptyBox.join 4 31360 case30lrrlrlllrrlrrrrrlrrrrlrrrlll case30lrrlrlllrrlrrrrrlrrrrlrrrllr

theorem case30lrrlrlllrrlrrrrrlrrrrlrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 20 5182) 4 30340) 28 47103) 2 12568) 28 25444) 19 6339) 1 20139) :=
  EmptyBox.join 19 9240 case30lrrlrlllrrlrrrrrlrrrrlrrrll case30lrrlrlllrrlrrrrrlrrrrlrrrlr

theorem case30lrrlrlllrrlrrrrrlrrrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 20 5182) 4 30340) 28 47103) 2 12568) 28 25444) 19 6339) :=
  EmptyBox.join 1 20139 case30lrrlrlllrrlrrrrrlrrrrlrrrl case30lrrlrlllrrlrrrrrlrrrrlrrrr

theorem case30lrrlrlllrrlrrrrrlrrrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 20 5182) 4 30340) 28 47103) 2 12568) 28 25444) :=
  EmptyBox.join 19 6339 case30lrrlrlllrrlrrrrrlrrrrlrrl case30lrrlrlllrrlrrrrrlrrrrlrrr

theorem case30lrrlrlllrrlrrrrrlrrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 20 5182) 4 30340) 28 47103) 2 12568) :=
  EmptyBox.join 28 25444 case30lrrlrlllrrlrrrrrlrrrrlrl case30lrrlrlllrrlrrrrrlrrrrlrr

theorem case30lrrlrlllrrlrrrrrlrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 20 5182) 4 30340) 28 47103) :=
  EmptyBox.join 2 12568 case30lrrlrlllrrlrrrrrlrrrrll case30lrrlrlllrrlrrrrrlrrrrlr

theorem case30lrrlrlllrrlrrrrrlrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 20 5182) 4 30340) :=
  EmptyBox.join 28 47103 case30lrrlrlllrrlrrrrrlrrrrl case30lrrlrlllrrlrrrrrlrrrrr

theorem case30lrrlrlllrrlrrrrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) 20 5182) :=
  EmptyBox.join 4 30340 case30lrrlrlllrrlrrrrrlrrrl case30lrrlrlllrrlrrrrrlrrrr

theorem case30lrrlrlllrrlrrrrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 5 30340) :=
  EmptyBox.join 20 5182 case30lrrlrlllrrlrrrrrlrrl case30lrrlrlllrrlrrrrrlrrr

theorem case30lrrlrlllrrlrrrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) :=
  EmptyBox.join 5 30340 case30lrrlrlllrrlrrrrrlrl case30lrrlrlllrrlrrrrrlrr

theorem case30lrrlrlllrrlrrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) :=
  EmptyBox.join 3 15256 case30lrrlrlllrrlrrrrrll case30lrrlrlllrrlrrrrrlr

theorem case30lrrlrlllrrlrrrrrrrllrllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 5 31091) 20 6050) 1 24148) 2 12568) 28 53796) 5 28711) :=
  EmptyBox.join 4 28379 case30lrrlrlllrrlrrrrrrrllrlllll case30lrrlrlllrrlrrrrrrrllrllllr

theorem case30lrrlrlllrrlrrrrrrrllrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 5 31091) 20 6050) 1 24148) 2 12568) 28 53796) :=
  EmptyBox.join 5 28711 case30lrrlrlllrrlrrrrrrrllrllll case30lrrlrlllrrlrrrrrrrllrlllr

theorem case30lrrlrlllrrlrrrrrrrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 5 31091) 20 6050) 1 24148) 2 12568) :=
  EmptyBox.join 28 53796 case30lrrlrlllrrlrrrrrrrllrlll case30lrrlrlllrrlrrrrrrrllrllr

theorem case30lrrlrlllrrlrrrrrrrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 5 31091) 20 6050) 1 24148) :=
  EmptyBox.join 2 12568 case30lrrlrlllrrlrrrrrrrllrll case30lrrlrlllrrlrrrrrrrllrlr

theorem case30lrrlrlllrrlrrrrrrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 5 31091) 20 6050) :=
  EmptyBox.join 1 24148 case30lrrlrlllrrlrrrrrrrllrl case30lrrlrlllrrlrrrrrrrllrr

theorem case30lrrlrlllrrlrrrrrrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 5 31091) :=
  EmptyBox.join 20 6050 case30lrrlrlllrrlrrrrrrrlll case30lrrlrlllrrlrrrrrrrllr

theorem case30lrrlrlllrrlrrrrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) :=
  EmptyBox.join 5 31091 case30lrrlrlllrrlrrrrrrrll case30lrrlrlllrrlrrrrrrrlr

theorem case30lrrlrlllrrlrrrrrrrrllrlllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) 2 12568) 20 10042) 5 28046) 1 21607) :=
  EmptyBox.join 3 15910 case30lrrlrlllrrlrrrrrrrrllrlllrll case30lrrlrlllrrlrrrrrrrrllrlllrlr

theorem case30lrrlrlllrrlrrrrrrrrllrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) 2 12568) 20 10042) 5 28046) :=
  EmptyBox.join 1 21607 case30lrrlrlllrrlrrrrrrrrllrlllrl case30lrrlrlllrrlrrrrrrrrllrlllrr

theorem case30lrrlrlllrrlrrrrrrrrllrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) 2 12568) 20 10042) :=
  EmptyBox.join 5 28046 case30lrrlrlllrrlrrrrrrrrllrllll case30lrrlrlllrrlrrrrrrrrllrlllr

theorem case30lrrlrlllrrlrrrrrrrrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) 2 12568) :=
  EmptyBox.join 20 10042 case30lrrlrlllrrlrrrrrrrrllrlll case30lrrlrlllrrlrrrrrrrrllrllr

theorem case30lrrlrlllrrlrrrrrrrrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) :=
  EmptyBox.join 2 12568 case30lrrlrlllrrlrrrrrrrrllrll case30lrrlrlllrrlrrrrrrrrllrlr

theorem case30lrrlrlllrrlrrrrrrrrllrrllrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) 20 10748) 1 21534) 3 15910) 5 31512) 19 5120) 29 32125) 28 24954) :=
  EmptyBox.join 2 12568 case30lrrlrlllrrlrrrrrrrrllrrllrlrlrl case30lrrlrlllrrlrrrrrrrrllrrllrlrlrr

theorem case30lrrlrlllrrlrrrrrrrrllrrllrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) 20 10748) 1 21534) 3 15910) 5 31512) 19 5120) 29 32125) :=
  EmptyBox.join 28 24954 case30lrrlrlllrrlrrrrrrrrllrrllrlrll case30lrrlrlllrrlrrrrrrrrllrrllrlrlr

theorem case30lrrlrlllrrlrrrrrrrrllrrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) 20 10748) 1 21534) 3 15910) 5 31512) 19 5120) :=
  EmptyBox.join 29 32125 case30lrrlrlllrrlrrrrrrrrllrrllrlrl case30lrrlrlllrrlrrrrrrrrllrrllrlrr

theorem case30lrrlrlllrrlrrrrrrrrllrrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) 20 10748) 1 21534) 3 15910) 5 31512) :=
  EmptyBox.join 19 5120 case30lrrlrlllrrlrrrrrrrrllrrllrll case30lrrlrlllrrlrrrrrrrrllrrllrlr

theorem case30lrrlrlllrrlrrrrrrrrllrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) 20 10748) 1 21534) 3 15910) :=
  EmptyBox.join 5 31512 case30lrrlrlllrrlrrrrrrrrllrrllrl case30lrrlrlllrrlrrrrrrrrllrrllrr

theorem case30lrrlrlllrrlrrrrrrrrllrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) 20 10748) 1 21534) :=
  EmptyBox.join 3 15910 case30lrrlrlllrrlrrrrrrrrllrrlll case30lrrlrlllrrlrrrrrrrrllrrllr

theorem case30lrrlrlllrrlrrrrrrrrllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) 20 10748) :=
  EmptyBox.join 1 21534 case30lrrlrlllrrlrrrrrrrrllrrll case30lrrlrlllrrlrrrrrrrrllrrlr

theorem case30lrrlrlllrrlrrrrrrrrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) 5 29416) :=
  EmptyBox.join 20 10748 case30lrrlrlllrrlrrrrrrrrllrrl case30lrrlrlllrrlrrrrrrrrllrrr

theorem case30lrrlrlllrrlrrrrrrrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4350) :=
  EmptyBox.join 5 29416 case30lrrlrlllrrlrrrrrrrrllrl case30lrrlrlllrrlrrrrrrrrllrr

theorem case30lrrlrlllrrlrrrrrrrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) :=
  EmptyBox.join 20 4350 case30lrrlrlllrrlrrrrrrrrlll case30lrrlrlllrrlrrrrrrrrllr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrlllrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) 19 5310) 28 46597) 4 31710) 20 6261) 19 10062) 5 28396) :=
  EmptyBox.join 3 15843 case30lrrlrlllrrlrrrrrrrrlrrlrrlllrllrlrl case30lrrlrlllrrlrrrrrrrrlrrlrrlllrllrlrr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrlllrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) 19 5310) 28 46597) 4 31710) 20 6261) 19 10062) :=
  EmptyBox.join 5 28396 case30lrrlrlllrrlrrrrrrrrlrrlrrlllrllrll case30lrrlrlllrrlrrrrrrrrlrrlrrlllrllrlr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrlllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) 19 5310) 28 46597) 4 31710) 20 6261) :=
  EmptyBox.join 19 10062 case30lrrlrlllrrlrrrrrrrrlrrlrrlllrllrl case30lrrlrlllrrlrrrrrrrrlrrlrrlllrllrr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrlllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) 19 5310) 28 46597) 4 31710) :=
  EmptyBox.join 20 6261 case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlll case30lrrlrlllrrlrrrrrrrrlrrlrrlllrllr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) 19 5310) 28 46597) 4 31710) 20 6296) 19 9862) 5 28359) :=
  EmptyBox.join 4 32154 case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlrrlrl case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlrrlrr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) 19 5310) 28 46597) 4 31710) 20 6296) 19 9862) :=
  EmptyBox.join 5 28359 case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlrrll case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlrrlr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) 19 5310) 28 46597) 4 31710) 20 6296) :=
  EmptyBox.join 19 9862 case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlrrl case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlrrr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) 19 5310) 28 46597) 4 31710) :=
  EmptyBox.join 20 6296 case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlrl case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlrr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrlllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) 19 5310) 28 46597) :=
  EmptyBox.join 4 31710 case30lrrlrlllrrlrrrrrrrrlrrlrrlllrll case30lrrlrlllrrlrrrrrrrrlrrlrrlllrlr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) 19 5310) :=
  EmptyBox.join 28 46597 case30lrrlrlllrrlrrrrrrrrlrrlrrlllrl case30lrrlrlllrrlrrrrrrrrlrrlrrlllrr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) :=
  EmptyBox.join 19 5310 case30lrrlrlllrrlrrrrrrrrlrrlrrllll case30lrrlrlllrrlrrrrrrrrlrrlrrlllr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) 19 5046) 28 45727) :=
  EmptyBox.join 3 15910 case30lrrlrlllrrlrrrrrrrrlrrlrrllrrll case30lrrlrlllrrlrrrrrrrrlrrlrrllrrlr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) 19 5046) :=
  EmptyBox.join 28 45727 case30lrrlrlllrrlrrrrrrrrlrrlrrllrrl case30lrrlrlllrrlrrrrrrrrlrrlrrllrrr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) 2 12317) :=
  EmptyBox.join 19 5046 case30lrrlrlllrrlrrrrrrrrlrrlrrllrl case30lrrlrlllrrlrrrrrrrrlrrlrrllrr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) 1 20518) :=
  EmptyBox.join 2 12317 case30lrrlrlllrrlrrrrrrrrlrrlrrlll case30lrrlrlllrrlrrrrrrrrlrrlrrllr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) 20 10015) :=
  EmptyBox.join 1 20518 case30lrrlrlllrrlrrrrrrrrlrrlrrll case30lrrlrlllrrlrrrrrrrrlrrlrrlr

theorem case30lrrlrlllrrlrrrrrrrrlrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) 28 34477) :=
  EmptyBox.join 20 10015 case30lrrlrlllrrlrrrrrrrrlrrlrrl case30lrrlrlllrrlrrrrrrrrlrrlrrr

theorem case30lrrlrlllrrlrrrrrrrrlrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 28 21678) :=
  EmptyBox.join 28 34477 case30lrrlrlllrrlrrrrrrrrlrrlrl case30lrrlrlllrrlrrrrrrrrlrrlrr

theorem case30lrrlrlllrrlrrrrrrrrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) :=
  EmptyBox.join 28 21678 case30lrrlrlllrrlrrrrrrrrlrrll case30lrrlrlllrrlrrrrrrrrlrrlr

theorem case30lrrlrlllrrlrrrrrrrrlrrrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 1 20513) 29 32125) 3 15910) :=
  EmptyBox.join 4 31710 case30lrrlrlllrrlrrrrrrrrlrrrlllrl case30lrrlrlllrrlrrrrrrrrlrrrlllrr

theorem case30lrrlrlllrrlrrrrrrrrlrrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 1 20513) 29 32125) :=
  EmptyBox.join 3 15910 case30lrrlrlllrrlrrrrrrrrlrrrllll case30lrrlrlllrrlrrrrrrrrlrrrlllr

theorem case30lrrlrlllrrlrrrrrrrrlrrrllrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 1 20513) 29 32125) 3 15910) 5 31305) 20 10442) 4 32002) :=
  EmptyBox.join 3 15635 case30lrrlrlllrrlrrrrrrrrlrrrllrlllrl case30lrrlrlllrrlrrrrrrrrlrrrllrlllrr

theorem case30lrrlrlllrrlrrrrrrrrlrrrllrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 1 20513) 29 32125) 3 15910) 5 31305) 20 10442) :=
  EmptyBox.join 4 32002 case30lrrlrlllrrlrrrrrrrrlrrrllrllll case30lrrlrlllrrlrrrrrrrrlrrrllrlllr

theorem case30lrrlrlllrrlrrrrrrrrlrrrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 1 20513) 29 32125) 3 15910) 5 31305) :=
  EmptyBox.join 20 10442 case30lrrlrlllrrlrrrrrrrrlrrrllrlll case30lrrlrlllrrlrrrrrrrrlrrrllrllr

theorem case30lrrlrlllrrlrrrrrrrrlrrrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 1 20513) 29 32125) 3 15910) :=
  EmptyBox.join 5 31305 case30lrrlrlllrrlrrrrrrrrlrrrllrll case30lrrlrlllrrlrrrrrrrrlrrrllrlr

theorem case30lrrlrlllrrlrrrrrrrrlrrrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 1 20513) 29 32125) 3 15910) :=
  EmptyBox.join 4 31710 case30lrrlrlllrrlrrrrrrrrlrrrllrrl case30lrrlrlllrrlrrrrrrrrlrrrllrrr

theorem case30lrrlrlllrrlrrrrrrrrlrrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 1 20513) 29 32125) :=
  EmptyBox.join 3 15910 case30lrrlrlllrrlrrrrrrrrlrrrllrl case30lrrlrlllrrlrrrrrrrrlrrrllrr

theorem case30lrrlrlllrrlrrrrrrrrlrrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 1 20513) :=
  EmptyBox.join 29 32125 case30lrrlrlllrrlrrrrrrrrlrrrlll case30lrrlrlllrrlrrrrrrrrlrrrllr

theorem case30lrrlrlllrrlrrrrrrrrlrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) :=
  EmptyBox.join 1 20513 case30lrrlrlllrrlrrrrrrrrlrrrll case30lrrlrlllrrlrrrrrrrrlrrrlr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrlllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) 5 31642) 28 26530) 19 5027) :=
  EmptyBox.join 28 37241 case30lrrlrlllrrlrrrrrrrrlrrrrlllrrl case30lrrlrlllrrlrrrrrrrrlrrrrlllrrr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) 5 31642) 28 26530) :=
  EmptyBox.join 19 5027 case30lrrlrlllrrlrrrrrrrrlrrrrlllrl case30lrrlrlllrrlrrrrrrrrlrrrrlllrr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) 5 31642) :=
  EmptyBox.join 28 26530 case30lrrlrlllrrlrrrrrrrrlrrrrllll case30lrrlrlllrrlrrrrrrrrlrrrrlllr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) :=
  EmptyBox.join 5 31642 case30lrrlrlllrrlrrrrrrrrlrrrrlll case30lrrlrlllrrlrrrrrrrrlrrrrllr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrlrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) 4 31710) 19 5116) 28 26394) :=
  EmptyBox.join 5 30824 case30lrrlrlllrrlrrrrrrrrlrrrrlrlrrl case30lrrlrlllrrlrrrrrrrrlrrrrlrlrrr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) 4 31710) 19 5116) :=
  EmptyBox.join 28 26394 case30lrrlrlllrrlrrrrrrrrlrrrrlrlrl case30lrrlrlllrrlrrrrrrrrlrrrrlrlrr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) 4 31710) :=
  EmptyBox.join 19 5116 case30lrrlrlllrrlrrrrrrrrlrrrrlrll case30lrrlrlllrrlrrrrrrrrlrrrrlrlr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrlrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) 4 31710) 1 19179) 5 30824) 29 32676) 1 18005) :=
  EmptyBox.join 2 12945 case30lrrlrlllrrlrrrrrrrrlrrrrlrrlrlrl case30lrrlrlllrrlrrrrrrrrlrrrrlrrlrlrr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrlrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) 4 31710) 1 19179) 5 30824) 29 32676) :=
  EmptyBox.join 1 18005 case30lrrlrlllrrlrrrrrrrrlrrrrlrrlrll case30lrrlrlllrrlrrrrrrrrlrrrrlrrlrlr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrlrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) 4 31710) 1 19179) 5 30824) :=
  EmptyBox.join 29 32676 case30lrrlrlllrrlrrrrrrrrlrrrrlrrlrl case30lrrlrlllrrlrrrrrrrrlrrrrlrrlrr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) 4 31710) 1 19179) :=
  EmptyBox.join 5 30824 case30lrrlrlllrrlrrrrrrrrlrrrrlrrll case30lrrlrlllrrlrrrrrrrrlrrrrlrrlr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) 4 31710) :=
  EmptyBox.join 1 19179 case30lrrlrlllrrlrrrrrrrrlrrrrlrrl case30lrrlrlllrrlrrrrrrrrlrrrrlrrr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) 3 15910) :=
  EmptyBox.join 4 31710 case30lrrlrlllrrlrrrrrrrrlrrrrlrl case30lrrlrlllrrlrrrrrrrrlrrrrlrr

theorem case30lrrlrlllrrlrrrrrrrrlrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) 20 10435) :=
  EmptyBox.join 3 15910 case30lrrlrlllrrlrrrrrrrrlrrrrll case30lrrlrlllrrlrrrrrrrrlrrrrlr

theorem case30lrrlrlllrrlrrrrrrrrlrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) 2 12568) :=
  EmptyBox.join 20 10435 case30lrrlrlllrrlrrrrrrrrlrrrrl case30lrrlrlllrrlrrrrrrrrlrrrrr

theorem case30lrrlrlllrrlrrrrrrrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) 5 29416) :=
  EmptyBox.join 2 12568 case30lrrlrlllrrlrrrrrrrrlrrrl case30lrrlrlllrrlrrrrrrrrlrrrr

theorem case30lrrlrlllrrlrrrrrrrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) 20 4374) :=
  EmptyBox.join 5 29416 case30lrrlrlllrrlrrrrrrrrlrrl case30lrrlrlllrrlrrrrrrrrlrrr

theorem case30lrrlrlllrrlrrrrrrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) 4 30943) :=
  EmptyBox.join 20 4374 case30lrrlrlllrrlrrrrrrrrlrl case30lrrlrlllrrlrrrrrrrrlrr

theorem case30lrrlrlllrrlrrrrrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) 28 52033) :=
  EmptyBox.join 4 30943 case30lrrlrlllrrlrrrrrrrrll case30lrrlrlllrrlrrrrrrrrlr

theorem case30lrrlrlllrrlrrrrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) 4 29621) :=
  EmptyBox.join 28 52033 case30lrrlrlllrrlrrrrrrrrl case30lrrlrlllrrlrrrrrrrrr

theorem case30lrrlrlllrrlrrrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) 3 15256) :=
  EmptyBox.join 4 29621 case30lrrlrlllrrlrrrrrrrl case30lrrlrlllrrlrrrrrrrr

theorem case30lrrlrlllrrlrrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) 29 30386) :=
  EmptyBox.join 3 15256 case30lrrlrlllrrlrrrrrrl case30lrrlrlllrrlrrrrrrr

theorem case30lrrlrlllrrlrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) 4 26988) :=
  EmptyBox.join 29 30386 case30lrrlrlllrrlrrrrrl case30lrrlrlllrrlrrrrrr

theorem case30lrrlrlllrrlrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) 2 11661) :=
  EmptyBox.join 4 26988 case30lrrlrlllrrlrrrrl case30lrrlrlllrrlrrrrr

theorem case30lrrlrlllrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) 29 27388) :=
  EmptyBox.join 2 11661 case30lrrlrlllrrlrrrl case30lrrlrlllrrlrrrr

theorem case30lrrlrlllrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) 29 20455) :=
  EmptyBox.join 29 27388 case30lrrlrlllrrlrrl case30lrrlrlllrrlrrr

theorem case30lrrlrlllrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) 3 13699) :=
  EmptyBox.join 29 20455 case30lrrlrlllrrlrl case30lrrlrlllrrlrr

theorem case30lrrlrlllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) 20 13697) :=
  EmptyBox.join 3 13699 case30lrrlrlllrrll case30lrrlrlllrrlr

theorem case30lrrlrlllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) 5 26988) :=
  EmptyBox.join 20 13697 case30lrrlrlllrrl case30lrrlrlllrrr

theorem case30lrrlrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 11525) :=
  EmptyBox.join 5 26988 case30lrrlrlllrl case30lrrlrlllrr

theorem case30lrrlrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) :=
  EmptyBox.join 3 11525 case30lrrlrllll case30lrrlrlllr

theorem case30lrrlrllrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 10127) :=
  EmptyBox.join 4 24785 case30lrrlrllrrlll case30lrrlrllrrllr

theorem case30lrrlrllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) :=
  EmptyBox.join 20 10127 case30lrrlrllrrll case30lrrlrllrrlr

theorem case30lrrlrllrrrlrrrrlrlrlrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) 29 28616) 2 14551) 3 14817) 28 50600) 19 5755) 1 21776) 20 5505) 4 29776) 1 19756) 28 22606) 4 31033) 3 15447) :=
  EmptyBox.join 5 30669 case30lrrlrllrrrlrrrrlrlrlrrlrrrl case30lrrlrllrrrlrrrrlrlrlrrlrrrr

theorem case30lrrlrllrrrlrrrrlrlrlrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) 29 28616) 2 14551) 3 14817) 28 50600) 19 5755) 1 21776) 20 5505) 4 29776) 1 19756) 28 22606) 4 31033) :=
  EmptyBox.join 3 15447 case30lrrlrllrrrlrrrrlrlrlrrlrrl case30lrrlrllrrrlrrrrlrlrlrrlrrr

theorem case30lrrlrllrrrlrrrrlrlrlrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) 29 28616) 2 14551) 3 14817) 28 50600) 19 5755) 1 21776) 20 5505) 4 29776) 1 19756) 28 22606) :=
  EmptyBox.join 4 31033 case30lrrlrllrrrlrrrrlrlrlrrlrl case30lrrlrllrrrlrrrrlrlrlrrlrr

theorem case30lrrlrllrrrlrrrrlrlrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) 29 28616) 2 14551) 3 14817) 28 50600) 19 5755) 1 21776) 20 5505) 4 29776) 1 19756) :=
  EmptyBox.join 28 22606 case30lrrlrllrrrlrrrrlrlrlrrll case30lrrlrllrrrlrrrrlrlrlrrlr

theorem case30lrrlrllrrrlrrrrlrlrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) 29 28616) 2 14551) 3 14817) 28 50600) 19 5755) 1 21776) 20 5505) 4 29776) :=
  EmptyBox.join 1 19756 case30lrrlrllrrrlrrrrlrlrlrrl case30lrrlrllrrrlrrrrlrlrlrrr

theorem case30lrrlrllrrrlrrrrlrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) 29 28616) 2 14551) 3 14817) 28 50600) 19 5755) 1 21776) 20 5505) :=
  EmptyBox.join 4 29776 case30lrrlrllrrrlrrrrlrlrlrl case30lrrlrllrrrlrrrrlrlrlrr

theorem case30lrrlrllrrrlrrrrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) 29 28616) 2 14551) 3 14817) 28 50600) 19 5755) 1 21776) :=
  EmptyBox.join 20 5505 case30lrrlrllrrrlrrrrlrlrll case30lrrlrllrrrlrrrrlrlrlr

theorem case30lrrlrllrrrlrrrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) 29 28616) 2 14551) 3 14817) 28 50600) 19 5755) :=
  EmptyBox.join 1 21776 case30lrrlrllrrrlrrrrlrlrl case30lrrlrllrrrlrrrrlrlrr

theorem case30lrrlrllrrrlrrrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) 29 28616) 2 14551) 3 14817) 28 50600) :=
  EmptyBox.join 19 5755 case30lrrlrllrrrlrrrrlrll case30lrrlrllrrrlrrrrlrlr

theorem case30lrrlrllrrrlrrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) 29 28616) 2 14551) 3 14817) :=
  EmptyBox.join 28 50600 case30lrrlrllrrrlrrrrlrl case30lrrlrllrrrlrrrrlrr

theorem case30lrrlrllrrrlrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) 29 28616) 2 14551) :=
  EmptyBox.join 3 14817 case30lrrlrllrrrlrrrrll case30lrrlrllrrrlrrrrlr

theorem case30lrrlrllrrrlrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) 29 28616) :=
  EmptyBox.join 2 14551 case30lrrlrllrrrlrrrrl case30lrrlrllrrrlrrrrr

theorem case30lrrlrllrrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) 29 20455) :=
  EmptyBox.join 29 28616 case30lrrlrllrrrlrrrl case30lrrlrllrrrlrrrr

theorem case30lrrlrllrrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) 5 28708) :=
  EmptyBox.join 29 20455 case30lrrlrllrrrlrrl case30lrrlrllrrrlrrr

theorem case30lrrlrllrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) 4 26988) :=
  EmptyBox.join 5 28708 case30lrrlrllrrrlrl case30lrrlrllrrrlrr

theorem case30lrrlrllrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) 20 11543) :=
  EmptyBox.join 4 26988 case30lrrlrllrrrll case30lrrlrllrrrlr

theorem case30lrrlrllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) 5 25070) :=
  EmptyBox.join 20 11543 case30lrrlrllrrrl case30lrrlrllrrrr

theorem case30lrrlrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) 3 13222) :=
  EmptyBox.join 5 25070 case30lrrlrllrrl case30lrrlrllrrr

theorem case30lrrlrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) 2 13224) :=
  EmptyBox.join 3 13222 case30lrrlrllrl case30lrrlrllrr

theorem case30lrrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 11 18415) :=
  EmptyBox.join 2 13224 case30lrrlrlll case30lrrlrllr

theorem case30lrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) :=
  EmptyBox.join 11 18415 case30lrrlrll case30lrrlrlr

theorem case30lrrlrrlllllrlllrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) 3 13417) 4 22357) 3 14343) 20 4153) :=
  EmptyBox.join 20 8033 case30lrrlrrlllllrlllrlrrl case30lrrlrrlllllrlllrlrrr

theorem case30lrrlrrlllllrlllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) 3 13417) 4 22357) 3 14343) :=
  EmptyBox.join 20 4153 case30lrrlrrlllllrlllrlrl case30lrrlrrlllllrlllrlrr

theorem case30lrrlrrlllllrlllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) 3 13417) 4 22357) :=
  EmptyBox.join 3 14343 case30lrrlrrlllllrlllrll case30lrrlrrlllllrlllrlr

theorem case30lrrlrrlllllrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) 3 13417) :=
  EmptyBox.join 4 22357 case30lrrlrrlllllrlllrl case30lrrlrrlllllrlllrr

theorem case30lrrlrrlllllrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) :=
  EmptyBox.join 3 13417 case30lrrlrrlllllrllll case30lrrlrrlllllrlllr

theorem case30lrrlrrlllllrllrrllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) 3 13407) 1 23731) 20 7764) 4 21894) 3 15134) 28 68629) :=
  EmptyBox.join 2 11421 case30lrrlrrlllllrllrrllrrll case30lrrlrrlllllrllrrllrrlr

theorem case30lrrlrrlllllrllrrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) 3 13407) 1 23731) 20 7764) 4 21894) 3 15134) :=
  EmptyBox.join 28 68629 case30lrrlrrlllllrllrrllrrl case30lrrlrrlllllrllrrllrrr

theorem case30lrrlrrlllllrllrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) 3 13407) 1 23731) 20 7764) 4 21894) :=
  EmptyBox.join 3 15134 case30lrrlrrlllllrllrrllrl case30lrrlrrlllllrllrrllrr

theorem case30lrrlrrlllllrllrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) 3 13407) 1 23731) 20 7764) :=
  EmptyBox.join 4 21894 case30lrrlrrlllllrllrrlll case30lrrlrrlllllrllrrllr

theorem case30lrrlrrlllllrllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) 3 13407) 1 23731) :=
  EmptyBox.join 20 7764 case30lrrlrrlllllrllrrll case30lrrlrrlllllrllrrlr

theorem case30lrrlrrlllllrllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) 3 13407) 1 23731) :=
  EmptyBox.join 4 21702 case30lrrlrrlllllrllrrrl case30lrrlrrlllllrllrrrr

theorem case30lrrlrrlllllrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) 3 13407) :=
  EmptyBox.join 1 23731 case30lrrlrrlllllrllrrl case30lrrlrrlllllrllrrr

theorem case30lrrlrrlllllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 2 10717) :=
  EmptyBox.join 3 13407 case30lrrlrrlllllrllrl case30lrrlrrlllllrllrr

theorem case30lrrlrrlllllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) :=
  EmptyBox.join 2 10717 case30lrrlrrlllllrlll case30lrrlrrlllllrllr

theorem case30lrrlrrlllllrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 3 13762) 29 37954) :=
  EmptyBox.join 2 10960 case30lrrlrrlllllrlrrll case30lrrlrrlllllrlrrlr

theorem case30lrrlrrlllllrlrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 3 13762) 29 37954) 2 10948) 1 25887) :=
  EmptyBox.join 5 23158 case30lrrlrrlllllrlrrrrll case30lrrlrrlllllrlrrrrlr

theorem case30lrrlrrlllllrlrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 3 13762) 29 37954) 2 10948) :=
  EmptyBox.join 1 25887 case30lrrlrrlllllrlrrrrl case30lrrlrrlllllrlrrrrr

theorem case30lrrlrrlllllrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 3 13762) 29 37954) :=
  EmptyBox.join 2 10948 case30lrrlrrlllllrlrrrl case30lrrlrrlllllrlrrrr

theorem case30lrrlrrlllllrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) 3 13762) :=
  EmptyBox.join 29 37954 case30lrrlrrlllllrlrrl case30lrrlrrlllllrlrrr

theorem case30lrrlrrlllllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 5 21642) :=
  EmptyBox.join 3 13762 case30lrrlrrlllllrlrl case30lrrlrrlllllrlrr

theorem case30lrrlrrlllllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) :=
  EmptyBox.join 5 21642 case30lrrlrrlllllrll case30lrrlrrlllllrlr

theorem case30lrrlrrlllllrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 3 14597) 2 10847) 4 21433) :=
  EmptyBox.join 20 5517 case30lrrlrrlllllrrrrrl case30lrrlrrlllllrrrrrr

theorem case30lrrlrrlllllrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 3 14597) 2 10847) :=
  EmptyBox.join 4 21433 case30lrrlrrlllllrrrrl case30lrrlrrlllllrrrrr

theorem case30lrrlrrlllllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) 3 14597) :=
  EmptyBox.join 2 10847 case30lrrlrrlllllrrrl case30lrrlrrlllllrrrr

theorem case30lrrlrrlllllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) 29 42687) :=
  EmptyBox.join 3 14597 case30lrrlrrlllllrrl case30lrrlrrlllllrrr

theorem case30lrrlrrlllllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 3 12129) :=
  EmptyBox.join 29 42687 case30lrrlrrlllllrl case30lrrlrrlllllrr

theorem case30lrrlrrlllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) :=
  EmptyBox.join 3 12129 case30lrrlrrllllll case30lrrlrrlllllr

theorem case30lrrlrrllllrlrllrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 2 14069) 3 13350) 1 24175) 20 7821) 5 21629) 29 42687) 3 14390) 28 67260) :=
  EmptyBox.join 5 23151 case30lrrlrrllllrlrllrlrll case30lrrlrrllllrlrllrlrlr

theorem case30lrrlrrllllrlrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 2 14069) 3 13350) 1 24175) 20 7821) 5 21629) 29 42687) 3 14390) :=
  EmptyBox.join 28 67260 case30lrrlrrllllrlrllrlrl case30lrrlrrllllrlrllrlrr

theorem case30lrrlrrllllrlrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 2 14069) 3 13350) 1 24175) 20 7821) 5 21629) 29 42687) :=
  EmptyBox.join 3 14390 case30lrrlrrllllrlrllrll case30lrrlrrllllrlrllrlr

theorem case30lrrlrrllllrlrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 2 14069) 3 13350) 1 24175) 20 7821) 5 21629) :=
  EmptyBox.join 29 42687 case30lrrlrrllllrlrllrl case30lrrlrrllllrlrllrr

theorem case30lrrlrrllllrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 2 14069) 3 13350) 1 24175) 20 7821) :=
  EmptyBox.join 5 21629 case30lrrlrrllllrlrlll case30lrrlrrllllrlrllr

theorem case30lrrlrrllllrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 2 14069) 3 13350) 1 24175) :=
  EmptyBox.join 20 7821 case30lrrlrrllllrlrll case30lrrlrrllllrlrlr

theorem case30lrrlrrllllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 2 14069) 3 13350) :=
  EmptyBox.join 1 24175 case30lrrlrrllllrlrl case30lrrlrrllllrlrr

theorem case30lrrlrrllllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) 2 14069) :=
  EmptyBox.join 3 13350 case30lrrlrrllllrll case30lrrlrrllllrlr

theorem case30lrrlrrllllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 2 12393) :=
  EmptyBox.join 2 14069 case30lrrlrrllllrl case30lrrlrrllllrr

theorem case30lrrlrrllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) :=
  EmptyBox.join 2 12393 case30lrrlrrlllll case30lrrlrrllllr

theorem case30lrrlrrlllrrllllllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) 2 12393) 3 14206) 28 68952) 3 12503) 2 10717) 20 7560) :=
  EmptyBox.join 1 25887 case30lrrlrrlllrrllllllrlll case30lrrlrrlllrrllllllrllr

theorem case30lrrlrrlllrrllllllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) 2 12393) 3 14206) 28 68952) 3 12503) 2 10717) :=
  EmptyBox.join 20 7560 case30lrrlrrlllrrllllllrll case30lrrlrrlllrrllllllrlr

theorem case30lrrlrrlllrrllllllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) 2 12393) 3 14206) 28 68952) 3 12503) :=
  EmptyBox.join 2 10717 case30lrrlrrlllrrllllllrl case30lrrlrrlllrrllllllrr

theorem case30lrrlrrlllrrllllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) 2 12393) 3 14206) 28 68952) :=
  EmptyBox.join 3 12503 case30lrrlrrlllrrlllllll case30lrrlrrlllrrllllllr

theorem case30lrrlrrlllrrlllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) 2 12393) 3 14206) :=
  EmptyBox.join 28 68952 case30lrrlrrlllrrllllll case30lrrlrrlllrrlllllr

theorem case30lrrlrrlllrrllllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) 2 12393) 3 14206) 2 10717) :=
  EmptyBox.join 4 26193 case30lrrlrrlllrrllllrll case30lrrlrrlllrrllllrlr

theorem case30lrrlrrlllrrllllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) 2 12393) 3 14206) 2 10717) :=
  EmptyBox.join 20 8111 case30lrrlrrlllrrllllrrl case30lrrlrrlllrrllllrrr

theorem case30lrrlrrlllrrllllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) 2 12393) 3 14206) :=
  EmptyBox.join 2 10717 case30lrrlrrlllrrllllrl case30lrrlrrlllrrllllrr

theorem case30lrrlrrlllrrllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) 2 12393) :=
  EmptyBox.join 3 14206 case30lrrlrrlllrrlllll case30lrrlrrlllrrllllr

theorem case30lrrlrrlllrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) :=
  EmptyBox.join 2 12393 case30lrrlrrlllrrllll case30lrrlrrlllrrlllr

theorem case30lrrlrrlllrrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) 2 12393) 3 14206) :=
  EmptyBox.join 2 10717 case30lrrlrrlllrrllrlrl case30lrrlrrlllrrllrlrr

theorem case30lrrlrrlllrrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) 2 12393) :=
  EmptyBox.join 3 14206 case30lrrlrrlllrrllrll case30lrrlrrlllrrllrlr

theorem case30lrrlrrlllrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 29 42687) :=
  EmptyBox.join 2 12393 case30lrrlrrlllrrllrl case30lrrlrrlllrrllrr

theorem case30lrrlrrlllrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) :=
  EmptyBox.join 29 42687 case30lrrlrrlllrrlll case30lrrlrrlllrrllr

theorem case30lrrlrrlllrrlrllrllrllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 20 3984) 3 14866) 20 8635) 1 25887) 5 23151) :=
  EmptyBox.join 2 10039 case30lrrlrrlllrrlrllrllrlllll case30lrrlrrlllrrlrllrllrllllr

theorem case30lrrlrrlllrrlrllrllrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 20 3984) 3 14866) 20 8635) 1 25887) :=
  EmptyBox.join 5 23151 case30lrrlrrlllrrlrllrllrllll case30lrrlrrlllrrlrllrllrlllr

theorem case30lrrlrrlllrrlrllrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 20 3984) 3 14866) 20 8635) :=
  EmptyBox.join 1 25887 case30lrrlrrlllrrlrllrllrlll case30lrrlrrlllrrlrllrllrllr

theorem case30lrrlrrlllrrlrllrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 20 3984) 3 14866) :=
  EmptyBox.join 20 8635 case30lrrlrrlllrrlrllrllrll case30lrrlrrlllrrlrllrllrlr

theorem case30lrrlrrlllrrlrllrllrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 20 3984) 3 14866) 5 23302) 20 9315) 1 25887) :=
  EmptyBox.join 4 26193 case30lrrlrrlllrrlrllrllrrllll case30lrrlrrlllrrlrllrllrrlllr

theorem case30lrrlrrlllrrlrllrllrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 20 3984) 3 14866) 5 23302) 20 9315) :=
  EmptyBox.join 1 25887 case30lrrlrrlllrrlrllrllrrlll case30lrrlrrlllrrlrllrllrrllr

theorem case30lrrlrrlllrrlrllrllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 20 3984) 3 14866) 5 23302) :=
  EmptyBox.join 20 9315 case30lrrlrrlllrrlrllrllrrll case30lrrlrrlllrrlrllrllrrlr

theorem case30lrrlrrlllrrlrllrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 20 3984) 3 14866) :=
  EmptyBox.join 5 23302 case30lrrlrrlllrrlrllrllrrl case30lrrlrrlllrrlrllrllrrr

theorem case30lrrlrrlllrrlrllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 20 3984) :=
  EmptyBox.join 3 14866 case30lrrlrrlllrrlrllrllrl case30lrrlrrlllrrlrllrllrr

theorem case30lrrlrrlllrrlrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) :=
  EmptyBox.join 20 3984 case30lrrlrrlllrrlrllrlll case30lrrlrrlllrrlrllrllr

theorem case30lrrlrrlllrrlrllrlrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 5 23151) :=
  EmptyBox.join 1 23265 case30lrrlrrlllrrlrllrlrrlll case30lrrlrrlllrrlrllrlrrllr

theorem case30lrrlrrlllrrlrllrlrrlrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 5 23151) 4 26193) 1 26129) 2 11457) 20 4448) :=
  EmptyBox.join 5 24033 case30lrrlrrlllrrlrllrlrrlrrllrl case30lrrlrrlllrrlrllrlrrlrrllrr

theorem case30lrrlrrlllrrlrllrlrrlrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 5 23151) 4 26193) 1 26129) 2 11457) :=
  EmptyBox.join 20 4448 case30lrrlrrlllrrlrllrlrrlrrlll case30lrrlrrlllrrlrllrlrrlrrllr

theorem case30lrrlrrlllrrlrllrlrrlrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 5 23151) 4 26193) 1 26129) 2 11457) 5 24033) :=
  EmptyBox.join 29 36006 case30lrrlrrlllrrlrllrlrrlrrlrrl case30lrrlrrlllrrlrllrlrrlrrlrrr

theorem case30lrrlrrlllrrlrllrlrrlrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 5 23151) 4 26193) 1 26129) 2 11457) :=
  EmptyBox.join 5 24033 case30lrrlrrlllrrlrllrlrrlrrlrl case30lrrlrrlllrrlrllrlrrlrrlrr

theorem case30lrrlrrlllrrlrllrlrrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 5 23151) 4 26193) 1 26129) :=
  EmptyBox.join 2 11457 case30lrrlrrlllrrlrllrlrrlrrll case30lrrlrrlllrrlrllrlrrlrrlr

theorem case30lrrlrrlllrrlrllrlrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 5 23151) 4 26193) :=
  EmptyBox.join 1 26129 case30lrrlrrlllrrlrllrlrrlrrl case30lrrlrrlllrrlrllrlrrlrrr

theorem case30lrrlrrlllrrlrllrlrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 5 23151) :=
  EmptyBox.join 4 26193 case30lrrlrrlllrrlrllrlrrlrl case30lrrlrrlllrrlrllrlrrlrr

theorem case30lrrlrrlllrrlrllrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) :=
  EmptyBox.join 5 23151 case30lrrlrrlllrrlrllrlrrll case30lrrlrrlllrrlrllrlrrlr

theorem case30lrrlrrlllrrlrllrlrrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 1 25887) 2 11457) :=
  EmptyBox.join 5 23151 case30lrrlrrlllrrlrllrlrrrlll case30lrrlrrlllrrlrllrlrrrllr

theorem case30lrrlrrlllrrlrllrlrrrlrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 1 25887) 2 11457) 5 23151) 4 26193) 29 40047) 5 24033) :=
  EmptyBox.join 4 27010 case30lrrlrrlllrrlrllrlrrrlrrrlrl case30lrrlrrlllrrlrllrlrrrlrrrlrr

theorem case30lrrlrrlllrrlrllrlrrrlrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 1 25887) 2 11457) 5 23151) 4 26193) 29 40047) :=
  EmptyBox.join 5 24033 case30lrrlrrlllrrlrllrlrrrlrrrll case30lrrlrrlllrrlrllrlrrrlrrrlr

theorem case30lrrlrrlllrrlrllrlrrrlrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 1 25887) 2 11457) 5 23151) 4 26193) 29 40047) :=
  EmptyBox.join 5 24033 case30lrrlrrlllrrlrllrlrrrlrrrrl case30lrrlrrlllrrlrllrlrrrlrrrrr

theorem case30lrrlrrlllrrlrllrlrrrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 1 25887) 2 11457) 5 23151) 4 26193) :=
  EmptyBox.join 29 40047 case30lrrlrrlllrrlrllrlrrrlrrrl case30lrrlrrlllrrlrllrlrrrlrrrr

theorem case30lrrlrrlllrrlrllrlrrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 1 25887) 2 11457) 5 23151) :=
  EmptyBox.join 4 26193 case30lrrlrrlllrrlrllrlrrrlrrl case30lrrlrrlllrrlrllrlrrrlrrr

theorem case30lrrlrrlllrrlrllrlrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 1 25887) 2 11457) :=
  EmptyBox.join 5 23151 case30lrrlrrlllrrlrllrlrrrlrl case30lrrlrrlllrrlrllrlrrrlrr

theorem case30lrrlrrlllrrlrllrlrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) 1 25887) :=
  EmptyBox.join 2 11457 case30lrrlrrlllrrlrllrlrrrll case30lrrlrrlllrrlrllrlrrrlr

theorem case30lrrlrrlllrrlrllrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) 29 37954) :=
  EmptyBox.join 1 25887 case30lrrlrrlllrrlrllrlrrrl case30lrrlrrlllrrlrllrlrrrr

theorem case30lrrlrrlllrrlrllrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) 3 14866) :=
  EmptyBox.join 29 37954 case30lrrlrrlllrrlrllrlrrl case30lrrlrrlllrrlrllrlrrr

theorem case30lrrlrrlllrrlrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 2 10780) :=
  EmptyBox.join 3 14866 case30lrrlrrlllrrlrllrlrl case30lrrlrrlllrrlrllrlrr

theorem case30lrrlrrlllrrlrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) :=
  EmptyBox.join 2 10780 case30lrrlrrlllrrlrllrll case30lrrlrrlllrrlrllrlr

theorem case30lrrlrrlllrrlrllrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 20 6238) 2 10730) 1 25887) 3 14866) :=
  EmptyBox.join 5 23151 case30lrrlrrlllrrlrllrrlrlrl case30lrrlrrlllrrlrllrrlrlrr

theorem case30lrrlrrlllrrlrllrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 20 6238) 2 10730) 1 25887) :=
  EmptyBox.join 3 14866 case30lrrlrrlllrrlrllrrlrll case30lrrlrrlllrrlrllrrlrlr

theorem case30lrrlrrlllrrlrllrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 20 6238) 2 10730) :=
  EmptyBox.join 1 25887 case30lrrlrrlllrrlrllrrlrl case30lrrlrrlllrrlrllrrlrr

theorem case30lrrlrrlllrrlrllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 20 6238) :=
  EmptyBox.join 2 10730 case30lrrlrrlllrrlrllrrll case30lrrlrrlllrrlrllrrlr

theorem case30lrrlrrlllrrlrllrrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 20 6238) 2 10772) 3 14084) 1 25887) :=
  EmptyBox.join 4 26193 case30lrrlrrlllrrlrllrrrrrll case30lrrlrrlllrrlrllrrrrrlr

theorem case30lrrlrrlllrrlrllrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 20 6238) 2 10772) 3 14084) :=
  EmptyBox.join 1 25887 case30lrrlrrlllrrlrllrrrrrl case30lrrlrrlllrrlrllrrrrrr

theorem case30lrrlrrlllrrlrllrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 20 6238) 2 10772) :=
  EmptyBox.join 3 14084 case30lrrlrrlllrrlrllrrrrl case30lrrlrrlllrrlrllrrrrr

theorem case30lrrlrrlllrrlrllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) 20 6238) :=
  EmptyBox.join 2 10772 case30lrrlrrlllrrlrllrrrl case30lrrlrrlllrrlrllrrrr

theorem case30lrrlrrlllrrlrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) 29 42687) :=
  EmptyBox.join 20 6238 case30lrrlrrlllrrlrllrrl case30lrrlrrlllrrlrllrrr

theorem case30lrrlrrlllrrlrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 3 12770) :=
  EmptyBox.join 29 42687 case30lrrlrrlllrrlrllrl case30lrrlrrlllrrlrllrr

theorem case30lrrlrrlllrrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) :=
  EmptyBox.join 3 12770 case30lrrlrrlllrrlrlll case30lrrlrrlllrrlrllr

theorem case30lrrlrrlllrrlrlrlrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 1 25808) 20 5196) 2 15151) 19 5472) 2 13551) 3 14283) :=
  EmptyBox.join 4 26193 case30lrrlrrlllrrlrlrlrlrlrl case30lrrlrrlllrrlrlrlrlrlrr

theorem case30lrrlrrlllrrlrlrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 1 25808) 20 5196) 2 15151) 19 5472) 2 13551) :=
  EmptyBox.join 3 14283 case30lrrlrrlllrrlrlrlrlrll case30lrrlrrlllrrlrlrlrlrlr

theorem case30lrrlrrlllrrlrlrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 1 25808) 20 5196) 2 15151) 19 5472) :=
  EmptyBox.join 2 13551 case30lrrlrrlllrrlrlrlrlrl case30lrrlrrlllrrlrlrlrlrr

theorem case30lrrlrrlllrrlrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 1 25808) 20 5196) 2 15151) :=
  EmptyBox.join 19 5472 case30lrrlrrlllrrlrlrlrll case30lrrlrrlllrrlrlrlrlr

theorem case30lrrlrrlllrrlrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 1 25808) 20 5196) :=
  EmptyBox.join 2 15151 case30lrrlrrlllrrlrlrlrl case30lrrlrrlllrrlrlrlrr

theorem case30lrrlrrlllrrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) 1 25808) :=
  EmptyBox.join 20 5196 case30lrrlrrlllrrlrlrll case30lrrlrrlllrrlrlrlr

theorem case30lrrlrrlllrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) 2 12393) :=
  EmptyBox.join 1 25808 case30lrrlrrlllrrlrlrl case30lrrlrrlllrrlrlrr

theorem case30lrrlrrlllrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) 28 72299) :=
  EmptyBox.join 2 12393 case30lrrlrrlllrrlrll case30lrrlrrlllrrlrlr

theorem case30lrrlrrlllrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 5 21629) :=
  EmptyBox.join 28 72299 case30lrrlrrlllrrlrl case30lrrlrrlllrrlrr

theorem case30lrrlrrlllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) :=
  EmptyBox.join 5 21629 case30lrrlrrlllrrll case30lrrlrrlllrrlr

theorem case30lrrlrrlllrrrlllllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 20 5278) 11 12541) :=
  EmptyBox.join 4 30083 case30lrrlrrlllrrrlllllrrll case30lrrlrrlllrrrlllllrrlr

theorem case30lrrlrrlllrrrlllllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 20 5278) :=
  EmptyBox.join 11 12541 case30lrrlrrlllrrrlllllrrl case30lrrlrrlllrrrlllllrrr

theorem case30lrrlrrlllrrrlllllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) :=
  EmptyBox.join 20 5278 case30lrrlrrlllrrrlllllrl case30lrrlrrlllrrrlllllrr

theorem case30lrrlrrlllrrrlllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) :=
  EmptyBox.join 5 21629 case30lrrlrrlllrrrllllll case30lrrlrrlllrrrlllllr

theorem case30lrrlrrlllrrrllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) :=
  EmptyBox.join 2 10717 case30lrrlrrlllrrrlllll case30lrrlrrlllrrrllllr

theorem case30lrrlrrlllrrrlllrlrlrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) 20 5386) 5 23162) 5 24040) 20 8974) :=
  EmptyBox.join 2 10146 case30lrrlrrlllrrrlllrlrlrrlll case30lrrlrrlllrrrlllrlrlrrllr

theorem case30lrrlrrlllrrrlllrlrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) 20 5386) 5 23162) 5 24040) :=
  EmptyBox.join 20 8974 case30lrrlrrlllrrrlllrlrlrrll case30lrrlrrlllrrrlllrlrlrrlr

theorem case30lrrlrrlllrrrlllrlrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) 20 5386) 5 23162) :=
  EmptyBox.join 5 24040 case30lrrlrrlllrrrlllrlrlrrl case30lrrlrrlllrrrlllrlrlrrr

theorem case30lrrlrrlllrrrlllrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) 20 5386) :=
  EmptyBox.join 5 23162 case30lrrlrrlllrrrlllrlrlrl case30lrrlrrlllrrrlllrlrlrr

theorem case30lrrlrrlllrrrlllrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) :=
  EmptyBox.join 20 5386 case30lrrlrrlllrrrlllrlrll case30lrrlrrlllrrrlllrlrlr

theorem case30lrrlrrlllrrrlllrlrrrlrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) 20 5196) 4 31211) 5 23151) 20 9282) 2 10013) 1 22688) 5 24033) :=
  EmptyBox.join 5 24545 case30lrrlrrlllrrrlllrlrrrlrlrlrl case30lrrlrrlllrrrlllrlrrrlrlrlrr

theorem case30lrrlrrlllrrrlllrlrrrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) 20 5196) 4 31211) 5 23151) 20 9282) 2 10013) 1 22688) :=
  EmptyBox.join 5 24033 case30lrrlrrlllrrrlllrlrrrlrlrll case30lrrlrrlllrrrlllrlrrrlrlrlr

theorem case30lrrlrrlllrrrlllrlrrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) 20 5196) 4 31211) 5 23151) 20 9282) 2 10013) :=
  EmptyBox.join 1 22688 case30lrrlrrlllrrrlllrlrrrlrlrl case30lrrlrrlllrrrlllrlrrrlrlrr

theorem case30lrrlrrlllrrrlllrlrrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) 20 5196) 4 31211) 5 23151) 20 9282) :=
  EmptyBox.join 2 10013 case30lrrlrrlllrrrlllrlrrrlrll case30lrrlrrlllrrrlllrlrrrlrlr

theorem case30lrrlrrlllrrrlllrlrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) 20 5196) 4 31211) 5 23151) :=
  EmptyBox.join 20 9282 case30lrrlrrlllrrrlllrlrrrlrl case30lrrlrrlllrrrlllrlrrrlrr

theorem case30lrrlrrlllrrrlllrlrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) 20 5196) 4 31211) :=
  EmptyBox.join 5 23151 case30lrrlrrlllrrrlllrlrrrll case30lrrlrrlllrrrlllrlrrrlr

theorem case30lrrlrrlllrrrlllrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) 20 5196) :=
  EmptyBox.join 4 31211 case30lrrlrrlllrrrlllrlrrrl case30lrrlrrlllrrrlllrlrrrr

theorem case30lrrlrrlllrrrlllrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 4 30083) :=
  EmptyBox.join 20 5196 case30lrrlrrlllrrrlllrlrrl case30lrrlrrlllrrrlllrlrrr

theorem case30lrrlrrlllrrrlllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) :=
  EmptyBox.join 4 30083 case30lrrlrrlllrrrlllrlrl case30lrrlrrlllrrrlllrlrr

theorem case30lrrlrrlllrrrlllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) :=
  EmptyBox.join 5 21629 case30lrrlrrlllrrrlllrll case30lrrlrrlllrrrlllrlr

theorem case30lrrlrrlllrrrlllrrlrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 20 5196) 28 55927) 2 11421) 5 22628) 5 23730) :=
  EmptyBox.join 3 15428 case30lrrlrrlllrrrlllrrlrllrrl case30lrrlrrlllrrrlllrrlrllrrr

theorem case30lrrlrrlllrrrlllrrlrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 20 5196) 28 55927) 2 11421) 5 22628) :=
  EmptyBox.join 5 23730 case30lrrlrrlllrrrlllrrlrllrl case30lrrlrrlllrrrlllrrlrllrr

theorem case30lrrlrrlllrrrlllrrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 20 5196) 28 55927) 2 11421) :=
  EmptyBox.join 5 22628 case30lrrlrrlllrrrlllrrlrlll case30lrrlrrlllrrrlllrrlrllr

theorem case30lrrlrrlllrrrlllrrlrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 20 5196) 28 55927) 2 11421) 19 5472) :=
  EmptyBox.join 3 15469 case30lrrlrrlllrrrlllrrlrlrrl case30lrrlrrlllrrrlllrrlrlrrr

theorem case30lrrlrrlllrrrlllrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 20 5196) 28 55927) 2 11421) :=
  EmptyBox.join 19 5472 case30lrrlrrlllrrrlllrrlrlrl case30lrrlrrlllrrrlllrrlrlrr

theorem case30lrrlrrlllrrrlllrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 20 5196) 28 55927) :=
  EmptyBox.join 2 11421 case30lrrlrrlllrrrlllrrlrll case30lrrlrrlllrrrlllrrlrlr

theorem case30lrrlrrlllrrrlllrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 20 5196) :=
  EmptyBox.join 28 55927 case30lrrlrrlllrrrlllrrlrl case30lrrlrrlllrrrlllrrlrr

theorem case30lrrlrrlllrrrlllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) :=
  EmptyBox.join 20 5196 case30lrrlrrlllrrrlllrrll case30lrrlrrlllrrrlllrrlr

theorem case30lrrlrrlllrrrlllrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 29 37954) 28 49987) :=
  EmptyBox.join 2 11421 case30lrrlrrlllrrrlllrrrrll case30lrrlrrlllrrrlllrrrrlr

theorem case30lrrlrrlllrrrlllrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 29 37954) :=
  EmptyBox.join 28 49987 case30lrrlrrlllrrrlllrrrrl case30lrrlrrlllrrrlllrrrrr

theorem case30lrrlrrlllrrrlllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) :=
  EmptyBox.join 29 37954 case30lrrlrrlllrrrlllrrrl case30lrrlrrlllrrrlllrrrr

theorem case30lrrlrrlllrrrlllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) :=
  EmptyBox.join 4 30083 case30lrrlrrlllrrrlllrrl case30lrrlrrlllrrrlllrrr

theorem case30lrrlrrlllrrrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) :=
  EmptyBox.join 2 10717 case30lrrlrrlllrrrlllrl case30lrrlrrlllrrrlllrr

theorem case30lrrlrrlllrrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) :=
  EmptyBox.join 3 14206 case30lrrlrrlllrrrllll case30lrrlrrlllrrrlllr

theorem case30lrrlrrlllrrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) :=
  EmptyBox.join 1 25308 case30lrrlrrlllrrrlll case30lrrlrrlllrrrllr

theorem case30lrrlrrlllrrrlrllrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 3 12943) 4 30083) 5 21629) 20 7759) :=
  EmptyBox.join 2 10717 case30lrrlrrlllrrrlrllrllll case30lrrlrrlllrrrlrllrlllr

theorem case30lrrlrrlllrrrlrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 3 12943) 4 30083) 5 21629) :=
  EmptyBox.join 20 7759 case30lrrlrrlllrrrlrllrlll case30lrrlrrlllrrrlrllrllr

theorem case30lrrlrrlllrrrlrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 3 12943) 4 30083) :=
  EmptyBox.join 5 21629 case30lrrlrrlllrrrlrllrll case30lrrlrrlllrrrlrllrlr

theorem case30lrrlrrlllrrrlrllrrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 3 12943) 4 30083) 29 47420) 2 10717) 5 21629) 5 23151) 20 8260) :=
  EmptyBox.join 4 31211 case30lrrlrrlllrrrlrllrrllrlll case30lrrlrrlllrrrlrllrrllrllr

theorem case30lrrlrrlllrrrlrllrrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 3 12943) 4 30083) 29 47420) 2 10717) 5 21629) 5 23151) :=
  EmptyBox.join 20 8260 case30lrrlrrlllrrrlrllrrllrll case30lrrlrrlllrrrlrllrrllrlr

theorem case30lrrlrrlllrrrlrllrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 3 12943) 4 30083) 29 47420) 2 10717) 5 21629) :=
  EmptyBox.join 5 23151 case30lrrlrrlllrrrlrllrrllrl case30lrrlrrlllrrrlrllrrllrr

theorem case30lrrlrrlllrrrlrllrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 3 12943) 4 30083) 29 47420) 2 10717) :=
  EmptyBox.join 5 21629 case30lrrlrrlllrrrlrllrrlll case30lrrlrrlllrrrlrllrrllr

theorem case30lrrlrrlllrrrlrllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 3 12943) 4 30083) 29 47420) :=
  EmptyBox.join 2 10717 case30lrrlrrlllrrrlrllrrll case30lrrlrrlllrrrlrllrrlr

theorem case30lrrlrrlllrrrlrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 3 12943) 4 30083) :=
  EmptyBox.join 29 47420 case30lrrlrrlllrrrlrllrrl case30lrrlrrlllrrrlrllrrr

theorem case30lrrlrrlllrrrlrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 3 12943) :=
  EmptyBox.join 4 30083 case30lrrlrrlllrrrlrllrl case30lrrlrrlllrrrlrllrr

theorem case30lrrlrrlllrrrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) :=
  EmptyBox.join 3 12943 case30lrrlrrlllrrrlrlll case30lrrlrrlllrrrlrllr

theorem case30lrrlrrlllrrrlrlrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) 20 3811) :=
  EmptyBox.join 4 30083 case30lrrlrrlllrrrlrlrlrrl case30lrrlrrlllrrrlrlrlrrr

theorem case30lrrlrrlllrrrlrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 5 21629) :=
  EmptyBox.join 20 3811 case30lrrlrrlllrrrlrlrlrl case30lrrlrrlllrrrlrlrlrr

theorem case30lrrlrrlllrrrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) :=
  EmptyBox.join 5 21629 case30lrrlrrlllrrrlrlrll case30lrrlrrlllrrrlrlrlr

theorem case30lrrlrrlllrrrlrlrrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 5 21629) 20 5997) 28 53430) :=
  EmptyBox.join 5 23151 case30lrrlrrlllrrrlrlrrlrlll case30lrrlrrlllrrrlrlrrlrllr

theorem case30lrrlrrlllrrrlrlrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 5 21629) 20 5997) :=
  EmptyBox.join 28 53430 case30lrrlrrlllrrrlrlrrlrll case30lrrlrrlllrrrlrlrrlrlr

theorem case30lrrlrrlllrrrlrlrrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 5 21629) 20 5997) :=
  EmptyBox.join 2 11421 case30lrrlrrlllrrrlrlrrlrrl case30lrrlrrlllrrrlrlrrlrrr

theorem case30lrrlrrlllrrrlrlrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 5 21629) :=
  EmptyBox.join 20 5997 case30lrrlrrlllrrrlrlrrlrl case30lrrlrrlllrrrlrlrrlrr

theorem case30lrrlrrlllrrrlrlrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) :=
  EmptyBox.join 5 21629 case30lrrlrrlllrrrlrlrrll case30lrrlrrlllrrrlrlrrlr

theorem case30lrrlrrlllrrrlrlrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) 1 22034) :=
  EmptyBox.join 20 6185 case30lrrlrrlllrrrlrlrrrll case30lrrlrrlllrrrlrlrrrlr

theorem case30lrrlrrlllrrrlrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) 4 30083) :=
  EmptyBox.join 1 22034 case30lrrlrrlllrrrlrlrrrl case30lrrlrrlllrrrlrlrrrr

theorem case30lrrlrrlllrrrlrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) 2 10717) :=
  EmptyBox.join 4 30083 case30lrrlrrlllrrrlrlrrl case30lrrlrrlllrrrlrlrrr

theorem case30lrrlrrlllrrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) 3 14206) :=
  EmptyBox.join 2 10717 case30lrrlrrlllrrrlrlrl case30lrrlrrlllrrrlrlrr

theorem case30lrrlrrlllrrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) 1 25308) :=
  EmptyBox.join 3 14206 case30lrrlrrlllrrrlrll case30lrrlrrlllrrrlrlr

theorem case30lrrlrrlllrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 29 42687) :=
  EmptyBox.join 1 25308 case30lrrlrrlllrrrlrl case30lrrlrrlllrrrlrr

theorem case30lrrlrrlllrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) :=
  EmptyBox.join 29 42687 case30lrrlrrlllrrrll case30lrrlrrlllrrrlr

theorem case30lrrlrrlllrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) 28 52073) :=
  EmptyBox.join 29 42687 case30lrrlrrlllrrrrll case30lrrlrrlllrrrrlr

theorem case30lrrlrrlllrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) 2 12393) :=
  EmptyBox.join 28 52073 case30lrrlrrlllrrrrl case30lrrlrrlllrrrrr

theorem case30lrrlrrlllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) 4 28138) :=
  EmptyBox.join 2 12393 case30lrrlrrlllrrrl case30lrrlrrlllrrrr

theorem case30lrrlrrlllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) 3 11199) :=
  EmptyBox.join 4 28138 case30lrrlrrlllrrl case30lrrlrrlllrrr

theorem case30lrrlrrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 24785) :=
  EmptyBox.join 3 11199 case30lrrlrrlllrl case30lrrlrrlllrr

theorem case30lrrlrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) :=
  EmptyBox.join 4 24785 case30lrrlrrllll case30lrrlrrlllr

theorem case30lrrlrrllrlllrllrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) 3 13769) 5 29189) 29 42687) 3 14561) 29 37954) 2 11630) 3 15618) :=
  EmptyBox.join 5 26906 case30lrrlrrllrlllrllrlrrl case30lrrlrrllrlllrllrlrrr

theorem case30lrrlrrllrlllrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) 3 13769) 5 29189) 29 42687) 3 14561) 29 37954) 2 11630) :=
  EmptyBox.join 3 15618 case30lrrlrrllrlllrllrlrl case30lrrlrrllrlllrllrlrr

theorem case30lrrlrrllrlllrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) 3 13769) 5 29189) 29 42687) 3 14561) 29 37954) :=
  EmptyBox.join 2 11630 case30lrrlrrllrlllrllrll case30lrrlrrllrlllrllrlr

theorem case30lrrlrrllrlllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) 3 13769) 5 29189) 29 42687) 3 14561) :=
  EmptyBox.join 29 37954 case30lrrlrrllrlllrllrl case30lrrlrrllrlllrllrr

theorem case30lrrlrrllrlllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) 3 13769) 5 29189) 29 42687) :=
  EmptyBox.join 3 14561 case30lrrlrrllrlllrlll case30lrrlrrllrlllrllr

theorem case30lrrlrrllrlllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) 3 13769) 5 29189) :=
  EmptyBox.join 29 42687 case30lrrlrrllrlllrll case30lrrlrrllrlllrlr

theorem case30lrrlrrllrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) 3 13769) :=
  EmptyBox.join 5 29189 case30lrrlrrllrlllrl case30lrrlrrllrlllrr

theorem case30lrrlrrllrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) :=
  EmptyBox.join 3 13769 case30lrrlrrllrllll case30lrrlrrllrlllr

theorem case30lrrlrrllrllrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) 29 42687) 3 14738) 2 14520) 5 29706) :=
  EmptyBox.join 29 37954 case30lrrlrrllrllrlrlll case30lrrlrrllrllrlrllr

theorem case30lrrlrrllrllrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) 29 42687) 3 14738) 2 14520) :=
  EmptyBox.join 5 29706 case30lrrlrrllrllrlrll case30lrrlrrllrllrlrlr

theorem case30lrrlrrllrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) 29 42687) 3 14738) :=
  EmptyBox.join 2 14520 case30lrrlrrllrllrlrl case30lrrlrrllrllrlrr

theorem case30lrrlrrllrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) 29 42687) :=
  EmptyBox.join 3 14738 case30lrrlrrllrllrll case30lrrlrrllrllrlr

theorem case30lrrlrrllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) 2 13170) :=
  EmptyBox.join 29 42687 case30lrrlrrllrllrl case30lrrlrrllrllrr

theorem case30lrrlrrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 28 83910) :=
  EmptyBox.join 2 13170 case30lrrlrrllrlll case30lrrlrrllrllr

theorem case30lrrlrrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) :=
  EmptyBox.join 28 83910 case30lrrlrrllrll case30lrrlrrllrlr

theorem case30lrrlrrllrrllllrlrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 3 14099) 29 39273) 20 3797) 3 15424) :=
  EmptyBox.join 5 26578 case30lrrlrrllrrllllrlrlrrl case30lrrlrrllrrllllrlrlrrr

theorem case30lrrlrrllrrllllrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 3 14099) 29 39273) 20 3797) :=
  EmptyBox.join 3 15424 case30lrrlrrllrrllllrlrlrl case30lrrlrrllrrllllrlrlrr

theorem case30lrrlrrllrrllllrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 3 14099) 29 39273) :=
  EmptyBox.join 20 3797 case30lrrlrrllrrllllrlrll case30lrrlrrllrrllllrlrlr

theorem case30lrrlrrllrrllllrlrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 3 14099) 29 39273) 20 4405) 2 11179) :=
  EmptyBox.join 3 15424 case30lrrlrrllrrllllrlrrrrl case30lrrlrrllrrllllrlrrrrr

theorem case30lrrlrrllrrllllrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 3 14099) 29 39273) 20 4405) :=
  EmptyBox.join 2 11179 case30lrrlrrllrrllllrlrrrl case30lrrlrrllrrllllrlrrrr

theorem case30lrrlrrllrrllllrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 3 14099) 29 39273) :=
  EmptyBox.join 20 4405 case30lrrlrrllrrllllrlrrl case30lrrlrrllrrllllrlrrr

theorem case30lrrlrrllrrllllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 3 14099) :=
  EmptyBox.join 29 39273 case30lrrlrrllrrllllrlrl case30lrrlrrllrrllllrlrr

theorem case30lrrlrrllrrllllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) :=
  EmptyBox.join 3 14099 case30lrrlrrllrrllllrll case30lrrlrrllrrllllrlr

theorem case30lrrlrrllrrllllrrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 4270) 3 14927) 3 13834) 1 23686) :=
  EmptyBox.join 20 7386 case30lrrlrrllrrllllrrlrlrll case30lrrlrrllrrllllrrlrlrlr

theorem case30lrrlrrllrrllllrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 4270) 3 14927) 3 13834) :=
  EmptyBox.join 1 23686 case30lrrlrrllrrllllrrlrlrl case30lrrlrrllrrllllrrlrlrr

theorem case30lrrlrrllrrllllrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 4270) 3 14927) :=
  EmptyBox.join 3 13834 case30lrrlrrllrrllllrrlrll case30lrrlrrllrrllllrrlrlr

theorem case30lrrlrrllrrllllrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 4270) :=
  EmptyBox.join 3 14927 case30lrrlrrllrrllllrrlrl case30lrrlrrllrrllllrrlrr

theorem case30lrrlrrllrrllllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) :=
  EmptyBox.join 20 4270 case30lrrlrrllrrllllrrll case30lrrlrrllrrllllrrlr

theorem case30lrrlrrllrrllllrrrlllrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) 3 13832) 28 50031) 5 26578) 28 22083) 19 4752) :=
  EmptyBox.join 2 11546 case30lrrlrrllrrllllrrrlllrllrrl case30lrrlrrllrrllllrrrlllrllrrr

theorem case30lrrlrrllrrllllrrrlllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) 3 13832) 28 50031) 5 26578) 28 22083) :=
  EmptyBox.join 19 4752 case30lrrlrrllrrllllrrrlllrllrl case30lrrlrrllrrllllrrrlllrllrr

theorem case30lrrlrrllrrllllrrrlllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) 3 13832) 28 50031) 5 26578) :=
  EmptyBox.join 28 22083 case30lrrlrrllrrllllrrrlllrlll case30lrrlrrllrrllllrrrlllrllr

theorem case30lrrlrrllrrllllrrrlllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) 3 13832) 28 50031) :=
  EmptyBox.join 5 26578 case30lrrlrrllrrllllrrrlllrll case30lrrlrrllrrllllrrrlllrlr

theorem case30lrrlrrllrrllllrrrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) 3 13832) :=
  EmptyBox.join 28 50031 case30lrrlrrllrrllllrrrlllrl case30lrrlrrllrrllllrrrlllrr

theorem case30lrrlrrllrrllllrrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) :=
  EmptyBox.join 3 13832 case30lrrlrrllrrllllrrrllll case30lrrlrrllrrllllrrrlllr

theorem case30lrrlrrllrrllllrrrllrllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) 28 52739) 4 30788) 19 4751) 28 22891) :=
  EmptyBox.join 5 26578 case30lrrlrrllrrllllrrrllrllrrl case30lrrlrrllrrllllrrrllrllrrr

theorem case30lrrlrrllrrllllrrrllrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) 28 52739) 4 30788) 19 4751) :=
  EmptyBox.join 28 22891 case30lrrlrrllrrllllrrrllrllrl case30lrrlrrllrrllllrrrllrllrr

theorem case30lrrlrrllrrllllrrrllrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) 28 52739) 4 30788) :=
  EmptyBox.join 19 4751 case30lrrlrrllrrllllrrrllrlll case30lrrlrrllrrllllrrrllrllr

theorem case30lrrlrrllrrllllrrrllrlrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) 28 52739) 4 30788) 28 23017) 19 4735) :=
  EmptyBox.join 5 26578 case30lrrlrrllrrllllrrrllrlrrrl case30lrrlrrllrrllllrrrllrlrrrr

theorem case30lrrlrrllrrllllrrrllrlrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) 28 52739) 4 30788) 28 23017) :=
  EmptyBox.join 19 4735 case30lrrlrrllrrllllrrrllrlrrl case30lrrlrrllrrllllrrrllrlrrr

theorem case30lrrlrrllrrllllrrrllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) 28 52739) 4 30788) :=
  EmptyBox.join 28 23017 case30lrrlrrllrrllllrrrllrlrl case30lrrlrrllrrllllrrrllrlrr

theorem case30lrrlrrllrrllllrrrllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) 28 52739) :=
  EmptyBox.join 4 30788 case30lrrlrrllrrllllrrrllrll case30lrrlrrllrrllllrrrllrlr

theorem case30lrrlrrllrrllllrrrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) 3 14927) :=
  EmptyBox.join 28 52739 case30lrrlrrllrrllllrrrllrl case30lrrlrrllrrllllrrrllrr

theorem case30lrrlrrllrrllllrrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 1 22507) :=
  EmptyBox.join 3 14927 case30lrrlrrllrrllllrrrlll case30lrrlrrllrrllllrrrllr

theorem case30lrrlrrllrrllllrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) :=
  EmptyBox.join 1 22507 case30lrrlrrllrrllllrrrll case30lrrlrrllrrllllrrrlr

theorem case30lrrlrrllrrllllrrrrrllllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 12861) 4 30788) 3 14662) :=
  EmptyBox.join 2 11546 case30lrrlrrllrrllllrrrrrllllrl case30lrrlrrllrrllllrrrrrllllrr

theorem case30lrrlrrllrrllllrrrrrllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 12861) 4 30788) :=
  EmptyBox.join 3 14662 case30lrrlrrllrrllllrrrrrlllll case30lrrlrrllrrllllrrrrrllllr

theorem case30lrrlrrllrrllllrrrrrlllrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 12861) 4 30788) 4 31620) 3 14503) :=
  EmptyBox.join 2 11546 case30lrrlrrllrrllllrrrrrlllrlrl case30lrrlrrllrrllllrrrrrlllrlrr

theorem case30lrrlrrllrrllllrrrrrlllrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 12861) 4 30788) 4 31620) :=
  EmptyBox.join 3 14503 case30lrrlrrllrrllllrrrrrlllrll case30lrrlrrllrrllllrrrrrlllrlr

theorem case30lrrlrrllrrllllrrrrrlllrrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 12861) 4 30788) 4 31620) 1 20559) 3 14818) 20 9386) 2 11618) 28 43187) :=
  EmptyBox.join 4 32102 case30lrrlrrllrrllllrrrrrlllrrlrlrll case30lrrlrrllrrllllrrrrrlllrrlrlrlr

theorem case30lrrlrrllrrllllrrrrrlllrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 12861) 4 30788) 4 31620) 1 20559) 3 14818) 20 9386) 2 11618) :=
  EmptyBox.join 28 43187 case30lrrlrrllrrllllrrrrrlllrrlrlrl case30lrrlrrllrrllllrrrrrlllrrlrlrr

theorem case30lrrlrrllrrllllrrrrrlllrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 12861) 4 30788) 4 31620) 1 20559) 3 14818) 20 9386) :=
  EmptyBox.join 2 11618 case30lrrlrrllrrllllrrrrrlllrrlrll case30lrrlrrllrrllllrrrrrlllrrlrlr

theorem case30lrrlrrllrrllllrrrrrlllrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 12861) 4 30788) 4 31620) 1 20559) 3 14818) :=
  EmptyBox.join 20 9386 case30lrrlrrllrrllllrrrrrlllrrlrl case30lrrlrrllrrllllrrrrrlllrrlrr

theorem case30lrrlrrllrrllllrrrrrlllrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 12861) 4 30788) 4 31620) 1 20559) :=
  EmptyBox.join 3 14818 case30lrrlrrllrrllllrrrrrlllrrll case30lrrlrrllrrllllrrrrrlllrrlr

theorem case30lrrlrrllrrllllrrrrrlllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 12861) 4 30788) 4 31620) :=
  EmptyBox.join 1 20559 case30lrrlrrllrrllllrrrrrlllrrl case30lrrlrrllrrllllrrrrrlllrrr

theorem case30lrrlrrllrrllllrrrrrlllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 12861) 4 30788) :=
  EmptyBox.join 4 31620 case30lrrlrrllrrllllrrrrrlllrl case30lrrlrrllrrllllrrrrrlllrr

theorem case30lrrlrrllrrllllrrrrrlll : EmptyBox (config 8 30) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 12861) :=
  EmptyBox.join 4 30788 case30lrrlrrllrrllllrrrrrllll case30lrrlrrllrrllllrrrrrlllr

theorem case30lrrlrrllrrllllrrrrrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) :=
  EmptyBox.join 11 12861 case30lrrlrrllrrllllrrrrrlll case30lrrlrrllrrllllrrrrrllr

theorem case30lrrlrrllrrllllrrrrrlrllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 14429) 4 30788) 2 11779) :=
  EmptyBox.join 4 29957 case30lrrlrrllrrllllrrrrrlrllrl case30lrrlrrllrrllllrrrrrlrllrr

theorem case30lrrlrrllrrllllrrrrrlrll : EmptyBox (config 8 30) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 14429) 4 30788) :=
  EmptyBox.join 2 11779 case30lrrlrrllrrllllrrrrrlrlll case30lrrlrrllrrllllrrrrrlrllr

theorem case30lrrlrrllrrllllrrrrrlrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 14429) 4 30788) 20 9958) :=
  EmptyBox.join 4 31620 case30lrrlrrllrrllllrrrrrlrlrll case30lrrlrrllrrllllrrrrrlrlrlr

theorem case30lrrlrrllrrllllrrrrrlrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 14429) 4 30788) :=
  EmptyBox.join 20 9958 case30lrrlrrllrrllllrrrrrlrlrl case30lrrlrrllrrllllrrrrrlrlrr

theorem case30lrrlrrllrrllllrrrrrlrl : EmptyBox (config 8 30) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) 11 14429) :=
  EmptyBox.join 4 30788 case30lrrlrrllrrllllrrrrrlrll case30lrrlrrllrrllllrrrrrlrlr

theorem case30lrrlrrllrrllllrrrrrlr : EmptyBox (config 8 30) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) 3 15393) :=
  EmptyBox.join 11 14429 case30lrrlrrllrrllllrrrrrlrl case30lrrlrrllrrllllrrrrrlrr

theorem case30lrrlrrllrrllllrrrrrl : EmptyBox (config 8 30) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) 1 22507) :=
  EmptyBox.join 3 15393 case30lrrlrrllrrllllrrrrrll case30lrrlrrllrrllllrrrrrlr

theorem case30lrrlrrllrrllllrrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) 3 14025) :=
  EmptyBox.join 1 22507 case30lrrlrrllrrllllrrrrrl case30lrrlrrllrrllllrrrrrr

theorem case30lrrlrrllrrllllrrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) 20 6824) :=
  EmptyBox.join 3 14025 case30lrrlrrllrrllllrrrrl case30lrrlrrllrrllllrrrrr

theorem case30lrrlrrllrrllllrrr : EmptyBox (config 8 30) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) 2 10932) :=
  EmptyBox.join 20 6824 case30lrrlrrllrrllllrrrl case30lrrlrrllrrllllrrrr

theorem case30lrrlrrllrrllllrr : EmptyBox (config 8 30) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) 4 29355) :=
  EmptyBox.join 2 10932 case30lrrlrrllrrllllrrl case30lrrlrrllrrllllrrr

theorem case30lrrlrrllrrllllr : EmptyBox (config 8 30) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) 3 12916) :=
  EmptyBox.join 4 29355 case30lrrlrrllrrllllrl case30lrrlrrllrrllllrr

theorem case30lrrlrrllrrllll : EmptyBox (config 8 30) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 30)) 20 20561) 4 19005) 2 9503) 29 80791) 5 19005) 29 34526) 20 11665) 29 53957) 5 25252) 4 26883) 1 26779) 5 28409) 29 45599) 2 12393) :=
  EmptyBox.join 3 12916 case30lrrlrrllrrlllll case30lrrlrrllrrllllr
