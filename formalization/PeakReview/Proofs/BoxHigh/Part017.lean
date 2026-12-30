module

public import PeakReview.Proofs.BoxHigh.Part016

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7994 leaves, numbered 131548 through 139541 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1cdd83c73836c6cd1acd86cd8d9a0ec6d1b3361cd8d9a1acd8d6359b03a6b1b346cd361b34d8d9a1b34d8d9a3669a8371cd1b361b34d8d91b34d8d9366986cb353568359b1ac6b361acd8d91acd8d93561b34d4d8d9a1b3334d68d5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1bc7839e1b8e6d0dc74d80f1e1bb0e9b0dc7341e39b0dc734369ac6cd1b34d80de36c1e3c371cd1ccd81e38e66c6c8d9b1b26cb03761d8d9a1ce8e9ac1ccd6359a359b0d66c6b41cd63668d66c359b1b34359b1ac6b3606cd358d9a3669b0d66c6cd0d9a6c6cd1b3341cd8d9a39a6c359b1b23669b1b26ccc3659a6ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrllrrrrl pass_llllrrrrrrllrlrlrrlrlrrllrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrllrrrl pass_llllrrrrrrllrlrlrrlrlrrllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrllrrl pass_llllrrrrrrllrlrlrrlrlrrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrllrl pass_llllrrrrrrllrlrlrrlrlrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrlll pass_llllrrrrrrllrlrlrrlrlrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x75a36663669a8e9ac7360d69acd0e569acd61c3669ac6b361b51ab5239c6b1b361acd8d91acd8d98d86cd35363660d5a6cb350e59a9ab2d3561c365a71b26ad1acd8d61b5a1ab5688d9a6a6b1ab346b361acd8d686b34d6359b06b34d6359b0d6a1acd8d9a3658d969a0d5a6d4b350d966a6b352d365870d66c6cd1b1b26b3346acd358d9a1b586ad5a23669b1b346cb1b334d86acd3586ab4d63586b34d63646ccd358d64d86b3334d560
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b8d8d9a359b1a8d9b1a9b2c3659a6b0d569ac6b0d9669ac6b1ac8d9669ac6b1ac9acd30
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6f1e0e786e39b0dc736039e1b8e6c371b0739c371b0d9b1ac6b360378dc1e3c371b1b341e38d9a68d9a69ab03761d361ce39b06cd358d9a3669b06d358d9a3669ac3669b1b341acd358d668d9a6a359a6a6ac1cd8d63668d669a8d669a9ab0d569ac0e6e1e39c1b4d63668d9a6b074d8d9a39b1ac3669b1acd0736358d66c359b1b2359b1b26ac1b8d8d9a359a6a359a6a6ac35669ac1b34d8d9a3669a8d9a6a6b0d59a6b0d59a6b1ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrlrlrll pass_llllrrrrrrllrlrlrrlrlrrlrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b39a68e69a6c359a6b0d9a6b1b343669ac6cd1b34d8359a6b1b346cd3586cd3636683669ac6b361b34d46cd353560d66c6b1acd86b34d91acd8d93561b2cd8d9835a6c6cd1b46ad49ab34d46acd358d9a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7370e6f03b1b71b41ce69a39a6ac1d8d9ac366c6cc0e79c1b98d9ac1cdb0db1b3078e3666a3666a6c35669ac359a6b1b340e6d86d8d9a1d8da366c1acd8d98d66c359b1ac1b36366359b0d66c6b0d9a6b1acd80e6e8739c1d8d98d66c366c6b076368d9b0e6c6b0d669ac6b360736358d9b0d66c6c8d66c6c9b2c0e6c7346cb46ccd361ab34d61acd358d9a1b3363668d9a6c1b3358d9a3669b0d66c6cd06cd358d66c3669a8d9a6a6ac1b34d6359b0d9a6a3669a9ab0d9669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrlrlrrll pass_llllrrrrrrllrlrlrrlrlrrlrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1e8dd0e78366726ac734d60dc6c9acd1cd8d86ad6839b1b46cd86b34d9a1acd8d9a360dc7361b3636686cd8d9a3666a1b34d4d58d59a0dac59cb1ab4e393568359ab46726d2c6cd3536364d6686d43669a9ac6b31acd1b33636686b4d6686b34d66c3839b1c9ab1ab346ccd86cd358d9a1acd358d66c1acd8d63669b0d5a6c86cd363668d99a8d9a6a6c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7370e6f03b1b71c87399a39a6c1d8d9ac3669ac0e79c1b98d9b0736c369ac1e38d58d9668d9a6b0d669ac6cd039b61b4d61d8d8d9b06b34d63668d9a6b06cd358d9a3669ac3669b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1e3783a79ba1e06f1e0e71ce39a366c07378f0378dc1e3c3669b2037c61d8de3639b01bb0ee1b39b1c81cf0e3b1b26b34738da0e9ac7346e39a1ad359a0dc731cd86b3636686b363668da0e786cd8d9a1cd8e68d9a6a1cd364d58d59a03761dc367363981cf383731b3581cf0d9b1b360e6c7361b34d439b1b31ab1ab343c71b2c6cb4d86b34d60739b1cd83c6e1b34d4371cc6cb1b2cd83672d1ccd361acd3583669a9ab1ab31b3361b33636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrlrlrrrlrl pass_llllrrrrrrllrlrlrrlrlrrlrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrlrlrrrll pass_llllrrrrrrllrlrlrrlrlrrlrlrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6e39bc70371e36b0373639b078dc3669a86e363563659a1b3963969b0d669ac0f8f06e39a6c8738d963969b06e68e66c3669ac1b34d4d58d59a3666c3666c6cd03731ccd61b34d61b4d6359a1b34d63668d9a6c1acd358d9a3669ac3669b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x770d9cd8e6c0d9cd8e6c1b639b0d9a6c83cf06ce6c6cc1b8d99a8e69a6c0e731b361acd8d9a1cd363668d99a86cd35356356686cd8d935635668d99ac0dc7361cd3636686cd8d9a3669a86cd8d935635668736398d58d9668d9a6b06cd3536364d668d66c6b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cdd839cf3c03cdd0f06e38f31cb86d364738e6c073c3747361b8e6837473878e61acd358d66c06f1b83c786e36366c0f1e1b3636686cd8d9a3669a80f8c6b75874da1e3701ce6e1cd839e1b8736358e69b01dc3673639b03673639b073639b0d9a6a074ec3b1b30dd1ce0d966a6cd35835966b1acd3586d0d669ac6cd86b4d91ab4d98e0f1cc6cd86b3636686cd8d9a3561b34d4d6356680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrlrlrrrrlrl pass_llllrrrrrrllrlrlrrlrlrrlrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrlrlrrrrll pass_llllrrrrrrllrlrlrrlrlrrlrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1d8e7370e6f00d9cde0e6ec06f0e6e0e6f1e06f1b839e1b363641d8db8e6839b4d1cd35803b86ce6ec1ce7601b8e73b06e39b40e6f073741d8d9ac3669ac3a6cc6b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrlrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrlrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrlrlrrrl pass_llllrrrrrrllrlrlrrlrlrrlrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrlrlrrl pass_llllrrrrrrllrlrlrrlrlrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrlrlrl pass_llllrrrrrrllrlrlrrlrlrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrlrll pass_llllrrrrrrllrlrlrrlrlrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x736358d668d669a8d66c6a6ac35669ac35669b0d59a6b1ac6c8d59a6b1ac6c9acb0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b8dc78db06ec3a6c0e6ec1e39c1b6399b0d9a6b0da6b1b340f1ce1b8e6c1b4d63668d9a6b074d6359a39a6b0d9a6c6cd03c786e39a399b06e39a366c3669b1b21b8d8d935998d6699a8366b1cb346ccd61b3358d9a1acd8d6359b06b36358d69b0d66c6c86cd363668d963669a9b06cd36364d96366668d6683b1cd86cd35874d636686ccd8d9a3669b06cd358d9a3669b0d66c6cd06cd358d668d9a6a3669a9ac1b34d635936698d9a69aa3559a86b36364d58d9668d99ac359a6c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrlrrlll pass_llllrrrrrrllrlrlrrlrlrrlrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b36364d58d59a3666b0d669ac6cd0d66c6b1acd8359b1ad1b34d86b34d90d9a6c6cd1b34d46cd35360d9a6c6cd1b34d46cd353586acd35835a6c9726cb1b334d60
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6cd3536359a359b0d66c6b43669ac6b360d669ac6b361ab50d66c6cd1b2c6cb4c35a6c6cd1b2c6ccd361ab34d60
  decide +kernel
