module

public import PeakReview.Proofs.BoxHigh.Part023

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7802 leaves, numbered 186492 through 194293 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6b7474d87360f46e1ce1acd8d9a39a6c0e71e1cd36366c1cd36366c3669a839b639b078dc366c6c86e39a365a36669b0359b1b346cd361ad36686b34d9a386cd35358d591b34d935635668d99b0366c6cd1cd361acd36686b363668da1b34d4d58d5986cd8d935635668d9a6b06cb35359a6b0366c6cc6cb1b2cd86b34d61ab34d636686ccd3668d9a6c1b334d9a3669b0d69b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6e3639b0d69b30d669b31c3669a9b1b30e66ac6acd1b3360e59a6acd60d966a6b34d61b0d669b346cd361acd686b4d9a383a6b1b34734d86cd3636686cd363668d69a86cd8d9356356683966a6ad4b4d5836a59cb1ad3538e4d961b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ab4da9672c38d9356ad19a35a7361c726acb46ccd8d9359a1ab5a1acd5a31ab358d69b0d8da90d5ad0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad39668ce4dac58dad166cb1b2d38d9359a1b51b589ab4d66c38d90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x73743c3cd8dc1b8f0d5ad078cd9a6cc366c731b074d6ccd0eb1acd03e31ccd69b341ad9b1cc39b1b1b073ccc3b1ad06b35a3393658e669b1b26b340e799874d687a370734d363598d668d66c6cd06ccd6359a359b0d9b1b34359a9acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1be383cc6b9a73603d1bce3700dc786d46d626b4e6c38d91ccd69cd839a7361c39b1ce1ad686ad68c0e66b686b68c734e70d8da91e69b8371b86d0dc786b4d9a1ad3668e06b4d966a0dcd8e70736370d66b41b8e366b1ccd8366c6cd86d41dc6399b36366c0d73639873638d5a06ad68b4da58d9b1b361b1b526ad38e41ad3668e3936b458d9b1cd86d46b526cb4d8d90d6b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrlrllll pass_llllrrrrrrllrlrlrrlrlrrrrlrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1e3760dc35ac6b346ccd873636683ac6b346b361d3639a1acd358d69b03a6c7346cd86cd3636686cd363668d9a6a0dc6d8734d8d9b06cd8d9b0d9a6a1b363668d58d966c0d5a6b1acd86d46d626b4d4e3646cd35358d598d668359a6b1b34d86ad686b4d9a31b34d4d8d91b34d4d58d59a3666c1ad3566a0d66c6c9ab1ab346cd3586b34d636686ad358d9a6c1acd35a3669b0dac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ab4d66c38e4d5a5a3669a9b1b26b3435ad0d66ad13566b1b34d86c6d48d99b1b346cd361acd36686b363668d86cd3535635660d69cb350d5a6d4b35870
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b5a2cd9639669acb4d5871b26b3568ce4368
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b2ce535a72cd19c9b58b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x798d7398e6c0dcdc37073c38d9ac6cd80ddc61d35b34d0366c6ce61b586ad689acd4d9b0e3691ce3c359a6c8d9a6cc6c3669a6c6cc0e6c7386b36686b4d9a386d36366c36a36a478cd9b1b30d9b1cd1b0e69a6c6b306ad3659ac0e66cd8d9a1b3639a3568734cd58d59a1d63668d69ac1ab4ce4d58d669ad06ccd38d9359a359b1b34356b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x79b1cd839c6e1b58371e1ad366c1b34d9b0d83b8f078e3669b36073366d1b3a60d9cc7361ab5680da9672c6b4d9a38e4d6b45835ad169b4b1b34e6c3636935a6cd46721b50d9ce46e3b1a1ab5a1ad359a31b2ce58e6a6b4368dac47370e783566b1cd358366b1cd361b50e6c6c6cd86b4d986ad366381ad3659ca1cb34dad166cb0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrllrll pass_llllrrrrrrllrlrlrrlrlrrrrlrllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ec3b86ce6c7340e79c1bc6366b039e1b8d8d9b073639b0d9b1b307363668d9a6a3669a9b078e3669a8d9a6a6b0d59a6b039cd8e6c1e370d9b1b306e39a3669a8d9a6a6b06ce69a39a69ab0d669b306cd8d98d58d59b0d9a6b0d59a6b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e37839e78781f1e0dc6e39a366c07378f0378dc1e3c366c6cd00de61d8dcd8db01bb0ee1b39b1cd01b8cec6b47361b8e6839d1d3586e361acd35a3669b03c6c7361b34d8d9b06cd36366c3669a839c6cd8d9b073639b0d9a6c87363668d968d969b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6cd358d9b0da8d6b13666a6c6c8d9a69ac6b346ccd835a6b350d5a6acd61c359a6b1b34d86d686ad688d99ac6cd1b34d61ad3636686cd363668da86cd364d58d59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x73743c37370f073c38e69ac6cd81cb66c734366c7346ccd41d35cd343ac6cd80f8c72e66c73606e6c730e71c6cd35073ccc3a6b60734d8d9b0d66b0d69b31c3669a9b1b239a66ac6acd1b336037661d35b078dc1cccd58d59a3669ac35a6b1b341ccd58d59a3669ac3a6b1b34359a6cd1b34d80d6e8e70e6e078dc39c35a6b1b34734d606e3c39a6b1b360e69b1b361b363640
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrlll pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x78ce9ad874d61b8e6839d874d61e3706ccd8d9a3669ac0f1b87361b34d6359b0734d6366c3669b20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6f8c3a6e6c6e039ba0dc674d63668dc6c1d3639b0dc6c359a6b3606e3639c359b1b34359b1b346b341b9b1b0e71c6cd350f19ab1ab36035b8e6c3c6c1b8dc39c359ac6cd81ce38d9b1b34366c6cd1acd41dc6399b34d435ac6b3606b358d66c3636a4d66a71c8d9a6a6b1acc6ccd03e31cb669a1b968e59b073b0e9ac1b34d4d58d59a3666c3669ac6cd06cd34d58d59a3666b0d9a6b1b343566b1b34d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x74de8df1839e03ce3878ce9b9a721d6366c1ba39c0379876373c39b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6f8c3a6e6c7380f1ba0dc71ad366c1b34d9b0d86cd8e6c356a35a6cc61ae6c730e6c71ab0e66b1acd0396cd8e6c1cd8e6c36a1ce3c35a6cc35a6cc7079c70f19ab435ab1acd06d2ce58d5a71c9ab03b8c78cd99a86b56359a1cec3a6b06ccd4d8d9359a3666c6cd06cd34d8d98d668d99b1b3435a6b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x798d6d39b03cd8e70738dc356b40de71b81dc783c66cd8d9b00d69cd1c726d68b1cd8e70dac35ad13669b361c6c839a73871b26b3668ce46e3c356b435a6cd18d9b1cd86d46d621ab568371e1b35399b06cd8d9b43686ce6a371b835a6b3435a6b358706b673478d839cc7386b4d9a0e71e1b3636686cd8d9a3681b2cd4d66ad19c9b2c1b52ce58d5a6cd871b26ad2d0da0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrlll pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrllr
