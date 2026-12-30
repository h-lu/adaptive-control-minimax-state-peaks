module

public import PeakReview.Proofs.BoxHigh.Part056

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7764 leaves, numbered 441413 through 449176 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b9bb8e073740e6f306f079c6e0dc786b4d9a0f1c6cd8d9cd06cd8e6c36b40f31ccd9b1cd81b9b1b839b1e1b34d9b0039c71e635b3a6a39b80dcdc3c1cf0e39a6b1b3603771874d734d01d35cd8e703b8c78ce69b1b36037473ccc0f1b1ce1ab4d9ac1b34d9b0d8734d8d9b0d5a8d5a9878cd9b1cd0d9b1cc6ad0e666b1acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ccddc781f1c399b34e6c06f30e9b9b1ce00df1c1e635cd39b01e8ddc7806e38d5ad0d5ad18d9a7361b46d235cd39b073639c36a1cd8dc35a6cd0d69b34700f46f3c3701cde606ce6c7360e6c7361acd6839bc1b86cd639a6ac1b358e66c36a0f3c3706e3c366c6cd81e33678e46f0e9b036763647a3706b4d59ac01b9b1b839c6e1ad3668371e1b36366d06cd8d9cd0dac0f8e1e38d9b1b3981ccdc74d1cdc0f1b1cdc1ab4d9ac035a6cd1c726d62c6cd8d9cd0dac36b135a6b3586c6c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrlrlrrll pass_llllrrrrrrllrlrlrrrrlllrrlrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e8e9e6f8e07374037b8c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrrlrlrrl pass_llllrrrrrrllrlrlrrrrlllrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrlrlrl pass_llllrrrrrrllrlrlrrrrlllrrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrlrll pass_llllrrrrrrllrlrlrrrrlllrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6cb396359ad1c726d4b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b9b1ce0e6c6e1acd9a0dc786cd6366c1b36366c36b03b8e1e38d9b1b39a07336734737039b1cdc1ad366b00d66cd1c726d62c6cd8d9b0dac36b18d69acd61b1b20d66cd1c726d62d1b3639b0dac36b18d69b3586c6c86b35683678e46e39c1ad3966b06b4d66b0d86b34d963b1b26b3435ad0d5ad1873760e70e69b2c74d4d9a0e69ab1d34e686ad683a6c7346e361acd359b06b34d9b0da06cb358d5ad19c9b4b06cb358d5ad1c726d2c36a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x73639c36b0dac635a6cd86c6c8dc71b34d9b06cd366c361b3639b0d66b4359ad1c0d669b2ce58359a6cb3961b0d5ad1c726d2c6cd639a6c36a36a4d69cb346c6c86b35a1acd68e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlllrrlrrllrl pass_llllrrrrrrllrlrlrrrrlllrrlrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrlrrlll pass_llllrrrrrrllrlrlrrrrlllrrlrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d8d9399c723a6b876c3710d69cb3435a72cd470db166cb1ce36364d59c721ad686b5a30ddc1e6399b06e8dd06e2cd9635b1b26b341b8cd3658d6c6c9acd0d6b41b6366359a39b1cd0d669acd8359a6b361b03966a6b5a334d960e59ac6b5a334da586d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x78cd9b1ce60d9b1cd86ad683c6e1cdd81acd4e69b2c1b358e69b2c36a0d7370e7a07378370d9ac78d3581b8f0ec6c9ae391bc3b86e303a69e391bc3b1b306b4e59a80d5ad19c9b4b1b358e69b2c368da935a72cd1c720d66b471c9b52c6cd6399b0da8dac4d69cb35871b21ab5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrlrrlrlll pass_llllrrrrrrllrlrlrrrrlllrrlrrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b3639b0da8dac4d69b35871b239b1b86b4d9b06b4d9b0d8734d8d9e34356b4356b47035a6cb35835a6cb3961b0d6b4669b4b1cb34d9a6cb0da36935a72cd1c721ab5a1ab5a30
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrlrrlrll pass_llllrrrrrrllrlrlrrrrlllrrlrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x771e0f1c6cf1c8de1d3580e66ec3cc6b60f46ec06ec3a6d839ba0d99a6cb1d8d9366680e9af1bb073c079e1c3719d358e68dc6c03a6a78e46f0ec6cc1ad3966a1ad3966b0d86e334d9635b1b26ccd0d6b435ad186e8e9d839ba0d99a6cb1d8d9359a0d669b2c74d4d9a1ab5a0ec6b1b346e361acd359b06b34d66c3680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cdf1839e0f3743706f0f0ec6c9ae391bc3b86e301b8e3a76c1d9e0d9c6c1bcc3a6b580ddc1e6399b06f239b581b8b3658e66c6c9ace3407c6399bb0e9ad83c6e80de37437073d0f0ec6cc6b3473639a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrlll pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6be61d35cdc39e8073771e00f473cf0dc0737981ccd9b1cd839b1cd86b35a0e6e1b86cd63c69ac1b358e66c36a0f3c3706e3c366c6cd81e38d9e391bb0e9ac0d9e391e8dc1ad3659ac00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrll pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b8e39a6c6ce68366c6ce61ab5a0de1d351cdd81cb34d9b2c1acd366cb0da0d7370e7a07370dc366b1cd356073d0dc3b1b26b8e473c3b86e20e9a9e391bc3b86c86b4e59a0356b471c9b4b1acd639a6cb0da8da935a72cd1c720
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7b8f03e31ccde1d8d47a37600f61d373760dc039e878734d58d9e390734d8d9e390d5ad06f0ec6c8f473b039669b2cd960e59a6acd961b41ccde1d351cdd80f1b8737606b3539a6cb039bb073d076364dc71c8f31cce1ada369076364d9c723b1ae1db0dc435a72cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrrll pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7d0cf31ccd9b1cd81ae6c73c0e6c6e1ad366b01bce3703b8e1e38d9b1b39803a79b1cd81e6c6e0e71b86b4d9b01ee383cc73366c73601b3639b0dac36b18d69b361b1b2371e1ad366c1ad366c361b3639b0d5ad0d66b4700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrrl pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrl pass_llllrrrrrrllrlrlrrrrlllrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrlrrlrl pass_llllrrrrrrllrlrlrrrrlllrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrlrrll pass_llllrrrrrrllrlrlrrrrlllrrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4e59a38e4dad19a36c5a6cb1b4dc36364d5ad19c86b5a1ad68c6b34da59cb0d8d90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x733cc7336c1ada738369b86c1bccdc0ee3878cd5ad00e9db0769b836786c1ece0f31ccd66d01b6334d9636786c6c9ab68e3903dc70798e66cd39b01e8de71e01b8f0d6b4356b463669cd86d1b48d6cd39b0734e70da1ce370d69b3435a6cd1c078e356b4356b470d9a7361b46d235cd39c1cd370da86e3c35a6cd0d69b347039669b52ce580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7d83f303b1b26e38e479c371c3c71b51b520e6738e47639c35b46c86b4e59a0f386cda1ada734366d1c1d3b4e683cd8dc1ce3c35ad01b4b39635a73471c9ad68cd06cb396366c6c6c9ad68cd0d6b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrlrrrlrl pass_llllrrrrrrllrlrlrrrrlllrrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrlrrrll pass_llllrrrrrrllrlrlrrrrlllrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1be60f0f33c1b8f0da878cd69b3435a73470798d6b4e683cd8dc1ce370d6b403b8e1e38da87335a734369cd87074d6d39c0f38f06e38d5ad01b52ce58da73871b26b5a3340e9ae6c7381e71e0dc71b34d9b01be383cc6ce6c73601cd8e70dac36b44d69b361b1b2371c6b4d9b06cd366c361b3639b0d5ad0d66b4701cd8dc35ad0d6b463669b361b1b2399b34e6c1b34e6c36873639b0d66cd0d69b34703569b2ce580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f383cc6b5b40f47ccdc03671c726b68cd1ccd6d0d6d18e69b86c6d20d9b1b26b68cd1d6c35b1c36786d1b521ad396683cd39c1cd370d86e3c359ad0d66cd1c1dc70f1c6b4d9a0e66cd8e6c1cd8e6c36b01b2ce58d66cd1c726d62c1b4b39635a73471c9b58cd0dac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrlrrrrll pass_llllrrrrrrllrlrlrrrrlllrrlrrrrlr
