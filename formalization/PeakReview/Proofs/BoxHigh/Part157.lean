module

public import PeakReview.Proofs.BoxHigh.Part156

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7491 leaves, numbered 1216568 through 1224058 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1bf8f03e3e077c731cd81f1b1cd83c786cd8d906f36390f34d1e33600fe1f807e1f03ceb0e9b30e71cd003f8f80fc3e079e58758d9873a39b00fe1f01f8783ce368d9b007d83f3c03bcd8e683cd391e38d5839d61d36606f69a0e6e83c786cd351b36364d1b2d4d3587334d6359a07375839b8399a6acc6b346b34d60f2c6cd1b335874d636686b34d6359a079c73473360e6e1cd86b34d6359a0e6c7361acd8d91cd358d9a35600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7f1e03f8e680f1e1cd63668e69ac1e39a371b435a6c6cd06e368d9b0d9a6a359b1b346ac1e3c3669a8d9b1b346ac3669a9a6acc0fc3c1b9c6d1ccd81b99b1b343c6c7361b34d41f1b839b34d439b2c734d341b34d6359b0d963669a98d599a8d9666b1b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x779bac1e39c079ce878e7039e1d8d98d99b0e6c6b406f8e70f1b03e398e6c1e3c369b1b3403fd0f807f1e01b8eb478e27334d91d366359a0f98763687a39b06cad4d69ac0f61d39878e686ad358d66c1b358d9a3669ac356a0f1e1cd358d9b06e39a366c359a6c86cd8d9b0d96359a6a680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlllll pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrllllr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7f381fc7803d8ce6e23cf078756a39c40f9e0ed683ad366878f0e0f8e1d9a6a1d58e69a078e79a7340f1e3ac0e785c9b52c78d38d59365a03f983e81f8e1d587563598763a39b01ec747358738e683d8763878e706ccd8d68d69b00d9b4a78db44da7345c85d49ab4d5966a2c75639a6939666a369ac6b3436a395a6b4d84d69ac6b3471b520
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7fe3c07f1803fd83e00e78d39723b4e686c9b8da8da73441f0ee18f9c1f1e0ed60356d2b941f8f03e3c1d69b340fc707c63ab035cd166d4a73636638d9365a0ed46d39a273639b0cda91d69a8e6c7270e69a69b21d41b3cd8e6873c361e38d58d9661d63668d99ac0fc70798dab07b0e9b0734d4b9356359a6b03d876361e8e6c1ab334d68d69b06d3598d668d9a6b0d5a6c80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlllrll pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlllrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7f1e07c6fa036cd4dc9b2c07b639bada00f3769cd80e6f34d01b3b46e273c38db4479a723c71c3c669ab200fe3ee007fcf01f6006d6b439a736139b1cec61c6ad7288e6cd94f1b89cf0b9073c63e1dc30da87b83cf0783e61e6368395a6ad4b350dc9ada2c6d8d9a4d65a840
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlllrl pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlllrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrllll pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlllr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f0fc0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlll pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrllr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f7079e0fbd6d039bcd8e6c00ede6c736039bcd8e4073cd39b06ce1b8d5b3439b1cd8479b1cd839e1ad350f1c6ac734d4d00de6f34d07374079bac1e39c0dc796399a3666b0e9ac6b34007e3c0f8f077c73878e607c731e360f1e1cd358d9b01bcd8e6c0f3639a1e3c365800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrll pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7ec3b1f7079e0dc1f36c0ee39b07356ce5003e781f1e0fcd8e6c0f37839bac06cdc9b8b1da3993666a037c73b078e701f1ce1e39c0f1e1d358d668e69ac000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrl pass_llllrrrrrrllrrllrrrlrllrrrrrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrrrll pass_llllrrrrrrllrrllrrrlrllrrrrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrrrl pass_llllrrrrrrllrrllrrrlrllrrrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrrl pass_llllrrrrrrllrrllrrrlrllrrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrl pass_llllrrrrrrllrrllrrrlrllrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrrl pass_llllrrrrrrllrrllrrrlrllrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrl pass_llllrrrrrrllrrllrrrlrllrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrllrrl pass_llllrrrrrrllrrllrrrlrllrrr

theorem pass_llllrrrrrrllrrllrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r pass_llllrrrrrrllrrllrrrlrllrl pass_llllrrrrrrllrrllrrrlrllrr

theorem pass_llllrrrrrrllrrllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrrrlrlll pass_llllrrrrrrllrrllrrrlrllr

theorem pass_llllrrrrrrllrrllrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7f218d9fa1c3763cb0e9aa3a6436ca7a368d3550e90dca7a3a8cd550
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ee0f31b943d1b43c71b29ccd35346aa93e36346d8e4d658734cd3551ad49aab528d6a954
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7d8763ac1ec3a6c0fcc1f41e69a399b0d9a6b0e9ac6cd037a1cdc1cd6635a3669a876368d9ac39b1ac36696a83e39a391b639a3669a6873634d536543c66ac6cb31b3346b363586b4b646b34d6359a3546aad1acab523b1e58758d661d8d8d9b06accd635a35a687334d98d668d669ac359b1a86b36358d64d58d66998734d635354d6598d51acb5335528
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1e3c39b1ad1b4d8371cd1b361acd8d90dc6c6cd86cd351acd8d9360f1e1b34d46cd8d9361b2cd358359a6a69ab31acd1acd3583669ac6b346ac6cd35346accd61ab3358d9a1b34d6359a0d9669ac6b346b34d61acd3646cd363668d583669ac6b346b34d61acd351b34d8d93546b2cd350
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7c73cd8e6c078f1e69a03e1f6079b87360f1e1cd8d6366c0f1e1b4d8d9a1b363668d960f3639a1e3c365878cd58d96680fb07d81e6c7360f1e1b34d43c71ab1b34d4d0f2c73346ccd6078f3639a0f34d1e38d583b1d61d3660d9b1b26ac6acd1b3361b3363580fb0ec743d1ce07d83e0eb1b346b361cd8d607c36c39ac6b46b23a6c6cd1cd346b34c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrlrrlllrrll pass_llllrrrrrrllrrllrrrlrlrrlllrrlr

theorem pass_llllrrrrrrllrrllrrrlrlrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1f60f83cb1ccd1b33587358d683c75874d9874e39a1accd8d68d6683b1d1cd8733586b4d351acd358d64d50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7c3e0f370e73078f0e6b1b34734d6078f0e69ac6cd8371b46cd86b34d41e6c7360f1e1b34d43c71b2c6cd35340de6e1cd81e6c7360f1e1cd358d9a073cd8e683cd8e478e35606e39b0dc6c35a6c6cd0d669ac6b361b2c359b1b26ac6cb34366c6c9ab1b2cd1b336039e6c736079b1cd0f1e1b2c1e3cb0eb1b341ccd8d9a3658d9a6a68d599ac35666b1b341e3c366c6c8d9b1b346ac3669a9a6acc399a6acc6b343666c6b46b4d80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrlrrlllrrrll pass_llllrrrrrrllrrllrrrlrlrrlllrrrlr

theorem pass_llllrrrrrrllrrllrrrlrlrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x78f1f1e3cd8e41ec3b1d00f61d8fa3a70f1b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.r pass_llllrrrrrrllrrllrrrlrlrrlllrrrl pass_llllrrrrrrllrrllrrrlrlrrlllrrrr

theorem pass_llllrrrrrrllrrllrrrlrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r pass_llllrrrrrrllrrllrrrlrlrrlllrrl pass_llllrrrrrrllrrllrrrlrlrrlllrrr

theorem pass_llllrrrrrrllrrllrrrlrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrlrrlllrl pass_llllrrrrrrllrrllrrrlrlrrlllrr

theorem pass_llllrrrrrrllrrllrrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrlrrllll pass_llllrrrrrrllrrllrrrlrlrrlllr

theorem pass_llllrrrrrrllrrllrrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7f703f8f003fc780fe301e3c3cf06f98763687a39b01b761d361b8e6839ba1cd86d358d9a3669a07c7836e36364366cb1cd34d00ff307c07c63e1c74d9a354d40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrrllrrrlrlrrlll pass_llllrrrrrrllrrllrrrlrlrrllr

theorem pass_llllrrrrrrllrrllrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6cfc3f01b9e73ce70f1b01e39e6c7201f1e3cd8e681ec3b1d603f07d81f1b1cd83c786cd8d90f1e1b2d46cd8d9360f34d1e3361b34d601cfc3b1d83d1d380fb0e9c3c6c1f43c3a6b1acd1cd201b9f87387b0e701f1b1e343e1e1b4b69073e363436a0f61dc3ec39b0f1cd01f3c0f31b941f83e83ad1ccc6b3474d98d683b1e69a1d8d98763a39ac1ab334d6359a6a0e71b4736351aa6b4b5a4c3e19cd29ce358d4d546aa81f863763e36390ea6a36436ca7a34a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrlrrll pass_llllrrrrrrllrrllrrrlrlrrlr
