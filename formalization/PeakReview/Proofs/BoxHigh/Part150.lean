module

public import PeakReview.Proofs.BoxHigh.Part149

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7726 leaves, numbered 1162326 through 1170051 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7fcf03cf07b340ff07e6d801fb81f9b1cd803dc336b9a23b8e6c1d5ad0766a6d360e6c7361c001ffcd8e6c07e6c73401fcd8e681f9603e6c7360ecd8d90ecd351cd8e4d83cd347561d359807f583e03f0f81e9c7347336000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7f9e31f0ee180ff3c0f8f076b40fc781f1f5b403b363c66da4000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7fa0fcd39b003fa0fcd3e1e3007d19ba479a73c60f5ca0f72728734fa1e8d080
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f363e781e783d403cd8f9e079e0f501b357a8e69cd84e69cd85d480
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrl pass_llllrrrrrrllrrllrrllrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrl pass_llllrrrrrrllrrllrrllrrrrr

theorem pass_llllrrrrrrllrrllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrrllrrrl pass_llllrrrrrrllrrllrrllrrrr

theorem pass_llllrrrrrrllrrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r pass_llllrrrrrrllrrllrrllrrl pass_llllrrrrrrllrrllrrllrrr

theorem pass_llllrrrrrrllrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrrllrl pass_llllrrrrrrllrrllrrllrr

theorem pass_llllrrrrrrllrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrrlll pass_llllrrrrrrllrrllrrllr

theorem pass_llllrrrrrrllrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x75e4e53bc8fb07b0e7109bc8fb07b0e710b95738bcd13cd1442f2ae785d9a279a28a93cab9e179a27668a2a5152a
  decide +kernel

theorem pass_llllrrrrrrllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrrll pass_llllrrrrrrllrrllrrlr

theorem pass_llllrrrrrrllrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1fa18d9f863738da36436a9ca8e90d6a7a8ca34eca78d8cc6a5734ab554a94fec1e07c63e1c734a1e8c7b83a70f468d99aa94f2e46e39a3546ab46d526aa35549e3e0f8f07371b46cd06cd53c69c9874d9a35437e1e07c68f1c6cd3073b0e9a8739c39b0d669a6a39b1ac6a6a8d965a355a90e7586d1b26aa7333558a8e56ca939a5b266aa956aa946ad54aa6aa4
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x79d4693d1cc69ab5528d54af349ccd51aa56aad4a952
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1acd358d66c3669a8d669a9a3659a6b0d9669ac6b34359a6b1acd835666b1ad1ad361aad435a69acd19b2d4c359a6b1ac9b29b34cd1aaa3954d66c6c99b26a6ad24d554a
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6aaaa
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e53c66a8d52b9956aa952
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x738da3a71b43596a8d99a6b1b334d18d68d9553553596b266aa54
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ab334d63669b0e355b24d68d6554
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d8f2c3ac6cd0ec747360d599ac6b46b48e669ab31acd1acd3586b36350d66c6b1aa5aca8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x73e39c3c7380f8e70f1b07c3c39a6b1b36039f1b1cd81e6c7343c786cb03c747358738e686b34d6359a1b33635a35a6c365a86cd34d668cd96a61ccd8d9a3563669a9a35666b03c7c1d358d668e69ac1ba39ac39c6d0d9a6c6b341ce39a399b0d669b235a6c6cd1ab078f0d9b1b2366c6cd1ab0d9a6a69ab306b36364d8d598d668d99b1ac0f1e1b4b647336366c3561b2d933661e33563659a3666c1ad34d69a1acd353356635a359a6b0d96a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrlrrrrlrl pass_llllrrrrrrllrrllrrrlrllrlrrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrlrrrrll pass_llllrrrrrrllrrllrrrlrllrlrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1f0f839a6c6cd360ec71cd1d38d686b2d643669b4d19ab530f1b61ad34d98734d63668d961b2d9335660d669b1b34d0d6669ac6b4d86c6b2d931ad1b34d4d356635a1aad6435a69ad266ad4c39b1c9aa6acc6ad1ab49b29acd34a4
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f1e3e363c6c07b0ee1e6c73403e1f81f61d387a39c0fb07c1d366359a39a6b03e1f06d34da68738da399b0d96c83e3639b078f0d9b1b21e3c3669a8d9b1b2680f87d81e5c8f1e1b0d99b0f2d478e346d3341cf8d8e6c0f2e4738c3b1e69a1d63998365b266ad4c6b46cb3358d603f383cc7560f47307d83e83cd3478cd1b34d61d358d607d0f0e9ab1a93b1d1cd47326b4a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrlrrrrrl pass_llllrrrrrrllrrllrrrlrllrlrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrlrrrrl pass_llllrrrrrrllrrllrrrlrllrlrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrllrlrrrl pass_llllrrrrrrllrrllrrrlrllrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrlrrl pass_llllrrrrrrllrrllrrrlrllrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r pass_llllrrrrrrllrrllrrrlrllrlrl pass_llllrrrrrrllrrllrrrlrllrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.l pass_llllrrrrrrllrrllrrrlrllrll pass_llllrrrrrrllrrllrrrlrllrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6d4ab6a5554
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x763ac3a6b0e9c734359a6b1ac8d99ac6b46b4d1acd30d669ac6a6a9b2a36695aa93655a94d69b1a9aa6cac6a94
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x73e3639b03cd8e6878f0d9a6a0ec79a68758d9a0e66c6cd1b2c6cd35346accd61ab3358d683c786cd8d91ccd8d9a3561b36364d35661e334d598d6686accd35a35a6c0f1c6ac6cb346accd86ccd8d686b4d8d91acd358d668d960ec747361ce361ad36351acd358d64d946b4d334d5435a6b1acd1c6d49ab2d1aab48
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f61d8f3639a07ce0f31d603f07d81f1cc7360f1e1b4d8d983c786cd351b36364d83cd351e33561cd34d603ec1f6079b1c8f1c6ac399a6acc3a6cc6b341e3cd343cb1ccd0ec7473583669a9a6b1acd1acd3580fb0e9c3c7307d0f83a6b1acd1cd341f0f0e69ac6a39c6d1b26b283e1b86b4d8d9a1cd358d9b0d961b36364d58d9661cd8e4d58d966359b06accd35a35a6c1acd3534d598d668d669ac3569b21acd8d6359a36698d669a9a1acd8d6359365359a668d550
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.l.r pass_llllrrrrrrllrrllrrrlrllrrlrlrl pass_llllrrrrrrllrrllrrrlrllrrlrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrllrrlrll pass_llllrrrrrrllrrllrrrlrllrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6e71cd1ccd839b878d86b3636683c731cd86b34d46d363668d5836cd8d91cd8e68d58734d34d59835a6c966a9b334d6839a6b1b361b46b4d49b2ccd46cb534d6359a1b50d9a6a69ab31acd1acd3586ad3661ad358d668c366c6b31acd1acd8d61ad3636686b34d6359b0d586b36364d58d598356cb350d69acd166d4a6cd353364d5a1359b1b26c6ac9acd1b3363586d46ad359a235a6c6cd1ab1b2cd1b3361ab33635a1ad3636686b34d6359b0d86b4d8d93563659836a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ab55a8b36a5359a6c99b26ad0ba4d5acd16359a6b1acd86d1ab4d49b2cb50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cf8e70f1b03e3639b078f0d9b1b20e79b1cc1e69a3c66b03a71cd1ccd86b34d46b4d8d9a3561acd3534d5986cd3534d598d6683e1e1cd358d9b0738e68e66c359a6a1ccd8d9a3658d9a6a6878e3658d9a6a68d599ac1b2cd358d9a359a6b03c786cd351b36364d86cb34d61ccd358d6686b34d6359a1ab3358d68d9a6c359a6a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x78f0ee39a1b8d961ce35639661d63668d99b037c70798d9b06ec3a6cc1cd34d3566359a359a6b03761d3661b8e6c1b33635a35a6c1b34d6359a359a6b0d66c6c83c7c1cd635a369b06e39a399b0d66c6c8738d8d9b0d9a6a359b1b26c0d599ac6b46cd361acd351acd8d98d86cd3534d986cd3534d598d66839ab1cd34d1accd61b3358d9a1b34d6359a1b33635a35a6c3669a86cd36359a3563669a9a1b34d6359a3563669a9a35666b06acb4d63669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x734d68d69b0da8d5b24d9a6a5b23669a9a6cc6b3436a356b3513569ac6b3616d48d669ac6b361ab1acd3531b2cd350
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x78f0f34d1ccd61ccd3661d366359a0de687636686e8e6b06b3358d9a3669ac0dd1d3586e39a1acd358d66c1b3358d68d69b0d9a6a0
  decide +kernel
