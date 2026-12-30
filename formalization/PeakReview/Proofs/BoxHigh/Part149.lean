module

public import PeakReview.Proofs.BoxHigh.Part148

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7990 leaves, numbered 1154336 through 1162325 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6e3ab672873639b09cf18f61e70f03a8d69b936d1611db2738b1da39e13c7871ab5a20f8770c7b83e3c1da81b95a0f9e07c783ab5a07e3c0fe0fa0766c76339a806d68ae53669b37217526ab659a8b078d7344e6c73616d48eb4d9a1cd8e78c273b18f61d8e0dab436729b64d584380
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7f1e07c7ed00ed394f1b89cf0ba901fe83ed39b003f9b1cdb203fc3b6873c23d68758e66007ae6878f09e3f036a35a6cd8479b91cf1b883c7dc06e5683f381f606e2ce53c716c9ab2d078cdb88f31e1d3643800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrlllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7ee0f3c1e0fc781f1e0eb4dc9b8a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f3639d8c0f363dc1dc307356d6d135cd140
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x79a7d0f47320f1f9e01e71749d283c7e78075749d286cdc8f3c1ecd07b3439e108
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6bd1bc26f0ba90bd4a93d4a94
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7f0f80f8f0799b1ccd80fe1f01f1e0f336399b00f1cd1e39a1aad691b364d68d99b31ad0ea1acb59336478e68f1cd0d696b48d99b31ad1b336635a1ab50d65ac99b303d8ead439b30ec756a1cd981f60fb03666ad49ad1b93356a635a078f0d696b48e6c6b1cd98d61ab507b1d5a873661d8e8e6b03ec1f41cb93356635a3599ac6b40f1e1acb591cd6358e6c6b0d5a81aad69a2ea4d4d69a6b4d19ab526b40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1fb0ec70f47380fa39c3c7307c3e0e6c6b46d3603f1b1cd81e6c7360f1e1b34d40eb1ccd1b33587358d9a1ad35359a1ab334d68d69b0ea1b34d8d668cd96a4734d6366c3563669a9a35666b03c7c1d3598d668e69ac1ba3a6b0dc7343669ac6b341b8e68e66d0d66c6c8d669ac6b361ab07c3c369b1b34399b1b361b2c366c6cd1ab1b2cc1ab4d92e4d536669ad03e1e1b4d3668738da366c365a86cd3668cd5a9878f0d963669a9a36599ac1ad34d69a1acd8d9a3356635a35666c6b43b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x73b4d0e6d1e3684e69cd16ad48e786d34da6878da371b4365b21cd3668cd5a983aa355ad3455b34d8d9a6c33596b24d684
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cd5bb44f3450e6e47c3da1cf084e6e47e43c6c85cab9e176689ca23c7875ad0e69cd84e6c7361c6ad923b34d473639a361cd34d356607b4e683cd8e6878f0da8379a68796399a0ea569ab2d3581bcb90ec6cc375874d98356a5a6a6b34d60f1e1ab1b34d4c6ccd1b3358d9a1d503d4a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1f363f078c0f34f87307356f24d40ff1e07c783ab6681f8f03e3875601f61ce1ec39c0f1e1d8e5c98d9a3b1cb31b3403b939455d7343c784f1e16ad923cd8e6878f0d69a878e36365a983ca8d5b345c9a9b36364cd59365a1355b34d85d520
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ffc1f600ff60fa003fc780fe3c01fc3e07c66d1d8e3681d9a6cd0f1e1ab641f87c0f638da39c6d03b34d9a1e39b0d96c803ff0f01fc7801fe3c07e603f1e0f336366c0ecd366873639b0d960f8e1d961d58e5a600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7fad07d01f87c0f38da39c6d01fc3c0f8f0799b1b3403f36391d5873598758e39b03dc1e63b07b0e9c1cd34d3663668d669ac0f61ce1e39c1ad34d69a1cd98d68e69ac365b20f38da366c1e398f1b0d66c6c878d8e6c3669a8d9b1b346c03765b23c6c78d86ad4397266cc3b2d91cd8e6c3561cb9336607e3639b03cb91e3c356a0f9b1cd07968f1c6ac0da69b4d19ab531ad1b34d4cd98d680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f9e079e0f6681fd83eb403f0f81e66d1ce36803ecd0e736139ce17726a23dc336b923b8e6c1d96c8739726078dd720f878f2e40d73455cd8e6c38d96c935a07370f8738355ad3439b26b4736635a1d403ec8e6e1365c8ecb647363c6c356a1cb9336607cd3c6c0f2e473a83f1b1e36079723786ad40ed3455b4d369a3356a4d680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrllllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1f466e91e69f0f183dc9ca0f72728734fa1e8c20f781de0f507e3f3c00f8fcf007669e783d43d473c201d2ae69f43d185d749d289dd274a283de07783d41f8f80f8f07669ccd8074ab9a78e617726a2764a1ea3784de17523b34ec7873641e3ec0ecba935078f0eb23669ce36108
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrllllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1cf0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ff41f9a7c3c6007f41f9a73403e8cdd23cd3c7307b4d41ec8e69cd8407fe781d8e1f8f03b1c03fe3c0ec70fc781d8e003f9a7340fcd39a01f8e63c73079a6b1cd3581d96c8e6c7361b07c731e3983734d639a6b036cb6473639b0c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7f383e3c1da83f18798e80fe383cc7560f61d381e3c3ab1cd34c72ccd474d6359a03f61d3878e607c73878d83e1e1cd358d9b00eda1cf09e3c38d5b34479a68f1c70e669ab21d472b4d5a969ab09b34d4b64d58d669ac2dab4474d98d668e6c6b43569b34359a6b1acd870d66c6cd1b1ab20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1f69cd83d43ab66873639b08f3639b075a6a1d9639a69a078f1e69cd80f61d8f2c0da73459b5a29cd8e68e3564d59681f0ec79a683d8763a0e6c7346c6b4d49ab3351cb3358d9a0f3639a1e3c3561e38d8d9661d63663666b072b4d6681f2c74735874e39a0f98763a1e8e706b33535a35a6c0f474e1e3986b34d6359b07358d68e69ac3669a80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlllllllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllllllllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1fc7e807eda07e6c73600f8cdb48ed39a19da8da736101fda73603f34d00fe69a0fa07cd8e687561d58e5a61d63a39ac00f669b3720e6c78e61c3c73c1e3c75cd01ab6d15ca1b937163c7389e3c2da908f6d0cf1ada23cd391e1d35907c3b1da0f70798ec0e569b4d2cd507b0ec7583d8763839a725c9ab1b334d60ed3478cc7334d474d98d6686d5a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllllllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlllllllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7dc1e783c1f8f03e3c1d69b3600ee939b458ed46d39b09cd8e6c38d5ad103ecd0d9cd84d9cd85dc9ca23b3723b8678d6d1073639ced0372b41ce75cd03c73cd8e6c036d15734e6c2ea4d69b34583c6e278f0b6a4769cd0f1e13c786d46cd36688701ed39b03cd8e78c1b356b503e6c7c3b8607dc1e783c1f3c0f8f0756cd00e786e4d6d163d46d39a273639b0b6a403a956ce536c9cf0b90b9356d68b394580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlllllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllllllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.l.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrllllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlrlrlllllr
