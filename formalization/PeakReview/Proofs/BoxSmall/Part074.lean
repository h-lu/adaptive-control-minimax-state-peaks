module

public import PeakReview.Proofs.BoxSmall.Part073

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
1260 leaves, numbered 573029 through 574288 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lrrlllr : small.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f70f03e1e371e3d06e39e00d9b1ce33b878d6c1c6e21e38de1b60d6f41b86b70e99b370db03cc6da60e6e8d72d03a7474e86c0366b472e4d1b3637b0e9dc071bc9af10dd68d9b4037c26f11d4f26e38f10dda3906ee1d1e30da378b4d479406b4d4da6b46cd40
  decide +kernel

theorem pass_lrrlll : small.l.r.r.l.l.l.ok :=
  Task.join small.l.r.r.l.l.l pass_lrrllll pass_lrrlllr

theorem pass_lrrllr : small.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7c3b1cd9e2e40f1b0f1e3c71e36e01ce71cb64e5b206dd0dd20
  decide +kernel

theorem pass_lrrll : small.l.r.r.l.l.ok :=
  Task.join small.l.r.r.l.l pass_lrrlll pass_lrrllr

theorem pass_lrrlr : small.l.r.r.l.r.ok := by
  apply Task.checked _ 0x738e7836736c1cdb037f01e3c7c73806de2f10d726cb1b38d9b9c7381e0d9b1e1b3738c3c01cfc3dc03c78b71ce06e70f1cdc0d9cf0737073b83c7366e036e1ce6d0039b973886cd8db96871e26cdb0b9b87800
  decide +kernel

theorem pass_lrrl : small.l.r.r.l.ok :=
  Task.join small.l.r.r.l pass_lrrll pass_lrrlr

theorem pass_lrrr : small.l.r.r.r.ok := by
  apply Task.checked _ 0x7e0f61f3f0fc003ce1e707c7e73c01e790f5b0f3f03600f37786de3b803be237ce100e6edd3a0d877a47000
  decide +kernel

theorem pass_lrr : small.l.r.r.ok :=
  Task.join small.l.r.r pass_lrrl pass_lrrr

theorem pass_lr : small.l.r.ok :=
  Task.join small.l.r pass_lrl pass_lrr

theorem pass_l : small.l.ok :=
  Task.join small.l pass_ll pass_lr

theorem pass_r : small.r.ok := by
  apply Task.checked _ 0x1f0fec20ffc5e207cf8f0f101ff83e07cb4799cc07e3879c0f1d4ecce403bce1e70771b60f80de4ced8d1e400fe790e6e0ec76076b61b001fb0bd840
  decide +kernel

theorem pass_root : small.ok :=
  Task.join small pass_l pass_r
