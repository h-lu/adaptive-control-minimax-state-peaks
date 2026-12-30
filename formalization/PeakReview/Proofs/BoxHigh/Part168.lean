module

public import PeakReview.Proofs.BoxHigh.Part167

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7930 leaves, numbered 1301390 through 1309319 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1fec1f407e87c0f638e6c39c6d01fc3c0f8f0766c6cd00fc1f701f31e1d3591d38e6839ce878e706b2cd4d5a6b03c73878e61acd358d66c1cd63668e69ac356a0f336366c1e398e6c359b1b21cd8e6c3666a366c6c9a03ee07f1c079c6d1ccd83c73878d86b4d366839b1cd86c6cb64c3b34d91cd8e68d58734e4d35660763e39a39b03cd8e6c1e3c359a6a0f3c1e6c6c8765a8e66839a6b1b361ab1acd3531ab3346ccd4d358d6680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7e781e783d41fe0fce00fe0fb01f19b91e63b0e6b200f1f07a8e6d84e6e17523b363b19e369073639bc0dcad0737a0e73b03956d34b9350f1b89b8b91d63993666a103c7c1ea39e139e17523ccd8e71b07370f1ce0d56b4d073639b0d8d96c906f34e6c0f34e6c1e3c3a839f61ce1e8e6c07c6c78d83c7c1b4d35a680ea55cd935a39b31ad0b55ad344d5a940
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrllll pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x79bf3c0f3c1ea0fc781f1e0ecb6401cdfc781f1e0ecb641f8f03e38765a800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7cdf7079e0f07e3c0f8f075a6cd0039bf8fc03f703ec07c66e47633a6a03fb07c07e1f03d38e68e66c000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrllll pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x78
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x78
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrl pass_llllrrrrrrllrrllrrrlrrlrrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrlll pass_llllrrrrrrllrrllrrrlrrlrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7f0f80f8e1e7e61d3878d07c693c66d286cc0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x73fc3e03f0f079c734733603f1e07c783b34d403fc3c0f8e1d9b1b20f9874e07f1e03f303ccd8d9b07398e6c359a6a1cd8e6c3653669a9a1d94e69a68d5680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1fc7c07c783b8e68dc73407f83e80fc3e07c71cd1ce36803ec1f9e01de6c7360797239e186f3639a0f2d1e38c0fe3701b79a681e3c3696c8dc6c6cd86ad4365b266cc3c786cb51b34d4d1b2ccd603e1cdc1b334d636669ac1da398d9a3ac7331b3343596b20f3ac3a6cc39c7341cdd0e6e0e669ac6b346b34d607370e730d669ac6b360e6b1b34734d61acb500
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6fe3c0f8f0779ce878e701f1ce1e3983c787358d68e69ac06f8e639b03e3639b078f0d9b1b200fc7c07e1f03bcd8e43cd3478cd0e761d35800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrlrrlllrl pass_llllrrrrrrllrrllrrrlrrlrrlrrlllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrlrrllll pass_llllrrrrrrllrrllrrrlrrlrrlrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrlrrlll pass_llllrrrrrrllrrllrrrlrrlrrlrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f87c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrlrrll pass_llllrrrrrrllrrllrrrlrrlrrlrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7cf80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrlrrl pass_llllrrrrrrllrrllrrrlrrlrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrlrl pass_llllrrrrrrllrrllrrrlrrlrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrll pass_llllrrrrrrllrrllrrrlrrlrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ff0c1c3fe307c0fe1e0f94e8da36683b34c78d8e4d50e9d51b40f4e8da3647b0e9c3c6c3959a9b1a83a7651b503d3b28da8c7b0e9d434f1b196d2a50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ec3b1e6c720f61d383d8731cd86ad34c754e663568d93546cacd472ad343f34d0ea6cc3c6c1f983c3c71b29b34d4c6aad1ab4d078f0d6963a71b1b26a8794f19a35686aad34d4cd95358d643ca7331ab46d26ca6cab534d48
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e69cd0f1e1b2d90d99ab530f34e6878f0d5a86ccd5a9835a69ad343669b3466b2d64c6b46cd3668cd65b2635a1d50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1fc781d8e1ee39b03b4703f8f01fc780756c8e6c736139725a3b2d91cd8e6c361cb933603e1f0734d639a6b07638e68ec71cd0d56b20fcd8e6c0eb46c3e6c736075a37181fc780fce036cb6473639b0d872e4cd86f0d96c8e6c7361b0e5b266c07c3e0d9a6b1b334d60ec71cd1d8e39a1acb590356c956cb64cd93585d52729b2d93366358d96c99b1ac3a8d69a6b4d1365a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cdf1cc78e603c73e39a3c6d00e6e1e39c1ad2ad699a6b075c8e71365a3cb91ce31b3343aa1cd3639a6c3355ac91ee0ec70f9c1d8e0d699a6b1ad334d60f2e4738c6ccd1d5a8e718d99a1ad2d6439a6c734d866b2d64c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrrlrlllrrl pass_llllrrrrrrllrrllrrrlrrlrrrlrlllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrlllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrlllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrllll pass_llllrrrrrrllrrllrrrlrrlrrrlrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f0f1f71cd81d9cd0dab507e363c6c0f34e46f0d5a803d8763f36390ea7330f1b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrlll pass_llllrrrrrrllrrllrrrlrrlrrrlrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ff1e03f8f007f0f81ec66d1d8e39a07669b3439b1e361aad641f87c0f638e68ec71cd03b34d9a1e363c6c365b201ec756a1cd98763ab50e6b039bac1e3c760734e68cd5a98d68e69c99ab531ad01fcc1f03f1e0f4e363643b29cd8e4d0e9c6d03d38da3647b0e9c39b0d569a40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrll pass_llllrrrrrrllrrllrrrlrrlrrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7e30e9c3c6c39569a6a3b29e3346ad1b4d1b28da6999aa8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x79c73473360f8786b4d8d90f1c6b29b36364d0eca7331ab4359666aa6c6c8e66c6cd86cb1acd35346cacd46cab5346b28
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7f0f80fc3e079c7361ce3680fe1e07c70ecd8d903e61d8e87a39c1b2ccd63668d9a6b075639663599b0e6b1ad0d69b1b341cd63668e69ac359a6a35a6c6c9aa1e398e6c3596369b1b26a8d959a83bac3a6cc39c7341f43e0d99ac6cd1acd3581f0f0d669ac6b360e71cd1ccd86b34d41e66c6cd83c786b34d90f1e1b29b34d4d06b34d6359b0d96359a6a68d9666a36599a9ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllllllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllllllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllllll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllllllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1f0ec7f1cc736079b1cd83c786cd3507cd343a9ccc03d8763e368e40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllllll pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7fe1b80fb3407f583e07cd3478e361ccd3661d366359a07b1b31b334734d60f61d3878e61acd358d641e71ce0f34d63643b29cd8d301ee361e69b1a8754e69a61d4e3683f8781f1c3b34d41f30e9c1e398e68d6539a6b1b268d9568d569a07e1e0f538da3643b29e36393540
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7ef0e6c07e6c7203f873703d366359a39a6b03cd8d68da6c1e398e6c359b1b20f3639b0766c6c87658e6c72680f9b1cd83cd358d90eca73639343ca71b41f8f03e3c1d9b1b20fc61d383c6c7361b34d46cd8d9346cb3351cacd4d80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7e3c0f8f81de69a1e58e6686e8e9ac03f87c07e1e0f38e68e66c03f8781f1e0ecd8d9a07e383cc75606e39a366c359a6a35a6c6cd1ab0d669a9a6acc3669b269ab31acd0799b1b360f1cc7361acd350e6c7361b2c6cd35343b2d47363934734d34d60d9666a6b46b34d607669a8e6c7346ac39a69a6acc3a6b31acd0d669ac6b360d9666b1b346b34d61acd3507b0e9c3c730d669ac6b360e9ac6b34734d61acd36439a6b1b361b2c6b34d9340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ff1b1cd80fcd3407e39c3c6c1e3c39a6b1b36078f0da6c6cd0d9b1b361b2c1e6c7343c786cb0f1c6ac6cb301f3639b078f0d9a6a1e3c3563669a9a1e58e668d99ac0fc781f1c3b2c1ec3b1d06cd8d9a35636598d599b0d599b1ad01fa1bc0f58e668d99ac39ac6b40f4d6359a39a6b07a39c3c6c35a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrlr
