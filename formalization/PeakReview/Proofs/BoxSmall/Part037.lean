module

public import PeakReview.Proofs.BoxSmall.Part036

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7739 leaves, numbered 285861 through 293599 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b366366cc359b4e1acd9c0eb475a1374e874e88f19cc78ce61b66b4d6838db561c36cd69ad071b6c381ba743a744d8dab51ad35a35a6b41b0dd3a1d3a26c6d5a8d69ad1ad35a0d83a7474e866c6b4d68e67272e43666cc6ccd986b366359b3037074e8e9d0cd8d69ad1cb939721b336636730d66cc6b36606e01b635a6b46b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6b4d68e6731cce60ecc7661d63ac0dc35a6b472e4e5c86ccd98d99b30e71c6db0c6e38db6181b6c0d69ad1cce6399cc1d98ecc3ac7581b86b4d68e5c9cb90d99b31b33661b8e36d86371c6ec3036d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ba33c63719e30dad3535a6b41c6d9ad35a0e1b56a6b4d6838db35a6b41c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6ccdc70d99b8e0d66e9d1d3a0e1acdd3a3a741c0eb475a1d68eb40d9ad35a1d3a3b1d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ad35a3969ad0e5c9cb91b8cd98dc66cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6ccd8d99b0d9c731b38d83671c6b8e1b363b0d6c703a6cd69ad03672c6ce58736ac0d9726cce472e4e5c87366b4d41b4d8e6d039c6c6ce1b36386d3636d0d6c366c7606cce63b0ec70d6cc761d8e81ad3535a6b4397272d1b33663666cc072ce5c8d9b0d9ab51ab53669b206b638e4ec71c8ec59d2c356a6b4d6872d353666c6cd80d69a6b635b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1b635a6b472d396838e6cd5870e9ab356a1c7368e0d69ad1cb4d686e33663666c39b1c6ce1b38e701b6c1b3563659b2e43706ad4d69a8d99b1b26ce38d9c0db60da6b61b80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad35a399c9cb90d99b31b33661acd98d66cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x758eb0eb1d60ce63666e31b33661ccd8e6b470e671cd381acd9b0d66b60eb61d6c06d5a8e9d1d3a03ac758758eb06731b33663666c3671b386ce3670366b473875a3d036ac74e8e9d00d69d2ccd8d9ab1b1b0d9b1b4cd83569ab365c8d8e706b4d6c67303ad875a1d68f40d69ad1ae4d721d3a3ac75806b4d9b1b361ad8d6c1ad8d99cc35a6b607a3c3d11ad35a35c9ae43a74758ec00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b35a6b435cc6b986b366359b30370dab51cb93968d99b31b336606e0d9ad35a1ae4d72359b31acd981b86d5a8e5a72d1b3398d99cc0d8397272e473398e67306b3670d66cc3b3361d99b01cdd3a06b4d68e67273390db61c6db0c6db0e37186b5a6a35a6b46b4d683636c6acd5a870dab51d33a741b1b4d6c380db35a6b406b4d68e6731cce60d66cc6b3661d99b0ecd80e6e9d035a6b472e4e5c86da38d98da71b30dab1b1b1cd8e1b4cd8d9c06d9ad35a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad35a3969cb4399c9cb91b8cd98dc66cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b3563566cb50d8d9b1b0d69ad1b1b38356a6ccd8d91b38e4d71c721b6c1ad35a3706ce58d9cb0db60e71b80e59cb91a6d8d86cd39b06b63398d6c1ce334cd699ad31a3666b4d6c0d66b4c6b66c035a6b472d35a1cb939723666cc6ccd980d9c71b8e1b3638d6c707638ec4ec747486cd69ad0d69ad1b339366680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6d368e3670d9c6ce0d6c6b61b86cd86cd8dc35b0369b46da1ad873370ec1b34d8db1b360d738356cd8760366b4d6872d35a366726cce40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4d68e5a72d0e67273391b33663666cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b3366359b0d99b386b3660eb1d87a3c0db1ba740d96c9b38e472e4e71c87366b4d40d66c6c9acd8d9c1e3c3c46d8dd21b363668e6cd580d69b361ad366c1ad366c35a6b607a3c3c46b4d68d69ad0e9d1d3a06b8e3935b1c7623a5c9d2c3566b4d686b4d4d66c6b3601ad3b0e70e9d1ce0d35a6b46b4d6874ba439672c6b46cd5a8d59b2d900
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6cd69ad0d69ad1b339366720d8dab51ab535a6a1b0d9ad35a1ad3536669ccd06c6d8d6c360e5c9cb46ccd98d99b306e33663666cc36c66c736386d338d9c0736ad41ad353969ad0d99b1b26ce363670376072d3968d99b31b3360d99cc6ccd86ce3670d9c6c0db560d59ab1cb3961b80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6e33663666cc39b35a6b41c6db0c735ab50e36d1836ad46b4d4d69ad06c74d6c386d8d59b0d8e6c706b4d68e5c9cb435b1ad86cd639b0370d9ab1ab36586e0d5a9ad351b3c61b1b4da3700db1ab535a6b40d99c9ccd1b8cd98d99b06ce3663671b0d9b1b1b361b36381cd9ad35a03666cc6ccd98736c38dc639b1c6cc1b4d68d8d9c399c6ce0d9b1b1b1ce361b33635b01b6356a6b4d681ad353666c6c8d9c726b638e439ad69a80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b635a6b47339399c838e6b4d68e5a72d070db1ad35a399c9cce41c7356a72d350e0d69ad1cb4e5a1b8cdc63719b8c3b1ab535a6b41c7366b4d68387356a6b4d6838e6cd58701b6ad41ab35a6b4366731b33986db0e36636c66cc0dc1ad35a3969cb43719b31b8cd9873566b4d438e6d1c39b3561c6e380db60d9ad351b3363668d99b1b3381b80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4d68e67273390d99b31b33661acd98d66cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6b4e9d1d3a19b1ad3535a6b435a6b46b58d6c0d874e8e9d0cd8d5a9ad351d33b186c1d3a2b4d99c9ace46ccd98d66cc1d63b0eb1e07360e9d15a6cd3668d66c6cd83c78788e701d5a3ad83ad1d681ad35a35c9ae43a74758eb00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6b4e9d1d3a19b1ad35a35a6b435c9ad1b366366cc0d874e8e9d0cd8d69ad1ad35a1ad35a35b31ad606c1ad366731b33986ccd98d99b307663b30eb1d60737483a74569b339366723666cc6ccd983b31d61d63ac0e6c07ac758568f63b0ad0eb475a06b4d68d726b90ec74758eb00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1d63ac3b1d60ce63666e31b33718733636c6acd69ad070e66c6d8d9ad35a0e06b374e866c359ba7434d83d3a3a743361e9d1d3a19b01ad69a8d69ad1d3a03ac758758eb06731b33718d99b8c399b1d366b4d6838733639b3561c0d66e93361acd99b07666c3b36036ad474e8e9d00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrlr
