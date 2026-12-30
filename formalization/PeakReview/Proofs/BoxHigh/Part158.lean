module

public import PeakReview.Proofs.BoxHigh.Part157

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7853 leaves, numbered 1224059 through 1231911 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7e1f60373e39e6c7340f61d8eb00fc3c7583d874e07e0fa0f34d1e33561ccd35874d6359a03c7d874e1e3981f1cc7343e1e1cd34d40373ec3b1d0f47380fa39c3c6c1f0f0e6c6b1b20ec79a68753507b0ec7d1ce1cd03e61e636a0fb07c1d366359a39a6b0763a39ac39c6d0d669ac6b21d38e68d9a35963669a6a6878cd53659a3540
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7c3f03cd8e6c1e3c39a6b1b341e3c366c6c8d9b1b346ac1e6c723c71ab0e669ab3039e6c736079b1cd83c786cd35073cd343cb1ccd06e368d9b0d9a6a359b1b26b0d9a6a69ac3669a9a6b1acd039e6c7341e69a3c66ac1e3ac3a6b06cd3534d598d668d669ac1e38d963669a9a35666b0d99ac6cd0d669ac6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cf0f31b586d3661d3636683e61d8da1ba39b06b3358d9a3669ac0f47361b8e686b34d6359b06cd8d68d69b0d9a6a0f1e1cd358d9b06e368d9b0d669a86cd8d9a3658d9a6a68359a6b1acd86cd351acd35346cb34d61b2d34d6359a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6fd839b80edd0e6e078f0ec6c6cd87363580e79b8736079b1cd83c786cd8d980f98763686e8e9ac1ccd34d6359a359a6b06d58e59a3599b0e66b1ad0d9a6c6b341b358d9a3669ac359a6a35a6c6cd1ab06e39a366c359b1b235a6c6cd1ab0d669a9a6acc0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r.l pass_llllrrrrrrllrrllrrrlrlrrrllrlllrll pass_llllrrrrrrllrrllrrrlrlrrrllrlllrlr

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7e3c0f8f0766c6cd03f1c1f18dab039b1cd86b363668734d63668d86cd8d9358d59873639a3563659a35666c0f8da366c1b8e6c359a6c86d8e6c3669a8d9a6c9b06d9a6a39b1c9ac39a69a6cc1ad352cd58d669ac0ecd8d91cd8e68d58734d34d5986d8d66359b06ccd35a35a6c1b2d34d6359a359a6b0d5a6c83d8763986e39b06b3358d68d69b06d3598d668d669ac359b1b21b36358d69b0d9a6a359b1b26c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1bf9e03f300ff1c0dec06e3e3c1d9a6a1d9639a69a1d8da369ac0376e873701e6e1cd83c7874d8d9a39a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrlrrrllrlllrrll pass_llllrrrrrrllrrllrrrlrlrrrllrlllrrlr

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e3c3fc780df8e01b8f8f0771cd1b3606d9b1b360e6c7361b34d41f1e0db34d436cb1cd34d01b8f8f06d9b1b21b669a8e6c726c1e636ac39a6cc0fc781f1c36cb507cc3b1b41cd8e68d58d9a6a68d599ac3599ac6cd01e6ec1cdc0f1e1d8e68d9a6b0e9ac6cd03c7874d98d668e69ac1ba39ac371cd0d9a6b1acd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r.r pass_llllrrrrrrllrrllrrrlrlrrrllrlllrrl pass_llllrrrrrrllrrllrrrlrlrrrllrlllrrr

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrlrrrllrlllrl pass_llllrrrrrrllrrllrrrlrlrrrllrlllrr

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.l pass_llllrrrrrrllrrllrrrlrlrrrllrllll pass_llllrrrrrrllrrllrrrlrlrrrllrlllr

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e39e6edc39b8078e79b1cd800f1e3e3c79683d8763a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.l pass_llllrrrrrrllrrllrrrlrlrrrllrlll pass_llllrrrrrrllrrllrrrlrlrrrllrllr

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6de6ff1c0e6ec01cde6e1cdc0079bcdd0e6e01e39e731cd803c7c1dbcc1cdd039e1f18dab0e69acc3b1b31acd80f1e1d8d9a3666c39ac6b41bb0e9cc371cd0d669ac6b3603cdc39cc1e3c39b1ac6d36078f0da6c6cd0d9b1b361b2c01cf8e7c6c73603c73cd3403e39e69a0f8763a07c3ec0f3639a1e3c3666a1e38d58d9668758d9a3666c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrrrlrlrrrllrll pass_llllrrrrrrllrrllrrrlrlrrrllrlr

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x73cde6ec1cdd00f1cf39c3c6c00f379b873980f1cf3639a01f0f83cdd0e6e078f0ec6cd1b3361cd8d681e3c39ac6cd1cd360dc7346cd86b4d8d9a07c731cd83e1e1b4d8d9a0f1e1b34d46cd8d935600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x78f0ff1e03f8f801b3cf07875ad0e6d847c783ad36683b36366c1cd8e6c36a01b3e3c1d9a6cda0766d1b8da0e6c7361ab59a07c7836cd8d9b036cd8d9a1cd8e6c365a80f781e783cda366c07e3c0f8f0766c6cd01b8e6c38d5ad44d9a9cd3585b5239b1cd86ad3646d363668e1b34d4d3564077e3c0737980e787c7836cd8d9a0db3636473639a3560f8e1cd961cd635980e787c70db34d436ac72d343b1b346ccd607e383cc6d583761d39839a726c6acc6b346ccd8d600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e6ff1e03f8f001cddbe30737400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l.r.l pass_llllrrrrrrllrrllrrrlrlrrrllrrllrll pass_llllrrrrrrllrrllrrrlrlrrrllrrllrlr

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1bcdfb81f9e0039bfc780dbe3c000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrlrrrllrrllrl pass_llllrrrrrrllrrllrrrlrlrrrllrrllrr

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrrrlrlrrrllrrlll pass_llllrrrrrrllrrllrrrlrlrrrllrrllr

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrlrrrllrrll pass_llllrrrrrrllrrllrrrlrlrrrllrrlr

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7c7c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrlrrrllrrl pass_llllrrrrrrllrrllrrrlrlrrrllrrr

theorem pass_llllrrrrrrllrrllrrrlrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrlrrrllrl pass_llllrrrrrrllrrllrrrlrlrrrllrr

theorem pass_llllrrrrrrllrrllrrrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrlrrrlll pass_llllrrrrrrllrrllrrrlrlrrrllr

theorem pass_llllrrrrrrllrrllrrrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6c
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrlrrrll pass_llllrrrrrrllrrllrrrlrlrrrlr

theorem pass_llllrrrrrrllrrllrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ff0f807fc1f400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrlrrrl pass_llllrrrrrrllrrllrrrlrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrrrlrlrrl pass_llllrrrrrrllrrllrrrlrlrrr

theorem pass_llllrrrrrrllrrllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrrlrlrl pass_llllrrrrrrllrrllrrrlrlrr

theorem pass_llllrrrrrrllrrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrll pass_llllrrrrrrllrrllrrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7d193e4719aad54a354
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d8ead439b30ec7561cd835a69ad3439a73466ad4c6b472e4cd5a98d686cb50d65ac99aa8e9c6c6a6a9aad2a4d54d69a6b4d19acb649a9aaa9352
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7653c6c69aaa354
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x78e796839b0f1e1ab51ccd364c6b46aa3e363c6c1f0f839a69cd21cccd96a61e53949acb52d28
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x77f1e0763b07e3c0ec7407c731e3983e1f0736358e69ac06fcc3a70e683ca78cd503c73e39c3dc1d8e01e39f4731c81f83f8f00ecd366878e6c365b21b4cd5a987669b3439b1e361ab50e5c99b303c7c6c78da079723c786ad41f1e0ee368d9b03b2d91b8e6c356a06d34da68cd65ac98d68da69b3466cb531ad03c71cd1d8e39a1ad2d646ccd98d635c99b1ac356a0fa1e1d539a698d5a3647c70ecd350ea9cb30e9c68d9569a47334ad6540
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrllrrl pass_llllrrrrrrllrrllrrrlrrlrllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrllrl pass_llllrrrrrrllrrllrrrlrrlrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrlll pass_llllrrrrrrllrrllrrrlrrlrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f8f03f0e1de5c873646c83e470f878f3639a07b0e9d41ce63c730d65ac8e6c6b1cd8d61ab50d96a668e695b2a47d87347a39a0f87c1b3598d68d99b31ac0f1e1acb591ccd8e668d0f8d8d1e3356946ad5435a69ad266ad49a91d4d98d4d2d55a546ab548
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrll pass_llllrrrrrrllrrllrrrlrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1f1b468f871ab4a356ca8d4d5553a6d1ad1b49aa72b3534a54
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7f61d3878e607c73878d83c78734d636681f3639a0f2c78cd503fc3c07f1a078f0e9ac6cd1cd3583747361b8da1ad363668371cd1b361acd351ad363668d583c786cd351b363668d51b34d4cd540fe307c1e3c3669a8d9b1b346ca36599aa8d5a91f1e0db3636436cd31cd8e4d0ea6d1ad0d9a6a66aa6b1ac83e8da391f0e359aa9a472b6950ec71cd8738da1ad363646b34d6359b0d961ad36364d36561b34d4cd953586aad34c6b34d4d35663568d6926b2ad546aaa8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7b0ec7f1b1c8794f19aa1e3680f61d3ca0f9c1d8f8da39a07cc3a741f30e9d0f1b0e599a9b1b23ab1b31acd1b4d1aca369a6a66ca8e599aa9b07d61d3661b8da0fa1f06ccd63668d9a6c0f8786b34d8d4738da3668d650ecd31e33546b3550d669ac6b269acb31ac6b21e58f19aa356a3693594d9a666aa6b1a9a1e363354da548
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrlllrl pass_llllrrrrrrllrrllrrrlrrlrrlllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllll pass_llllrrrrrrllrrllrrrlrrlrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7b254ab569a654
  decide +kernel
