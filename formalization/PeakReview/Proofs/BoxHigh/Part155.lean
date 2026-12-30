module

public import PeakReview.Proofs.BoxHigh.Part154

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7936 leaves, numbered 1201232 through 1209167 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x79cf8e70f1cc078e79b1cd803c787c73a1e39c0f1e1d366359a39b1ad03c7c1cd635a39a6c1b8e68d9b0d66c6cd03e398e6c1f0f0da6c6cd078f0d9a6a366c6cd1ab00f1f07c731cd83e1e1cd358d9a0f1e1b3636473363668d583cd8e6878e365878cd6356606f3639b03cd8e6c1e3c366c6c8379b1c879a68f19b0371b46cd86cd351acd8d9361b34d4d3661b34d4d3598d6680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrllrrrrrllrrrlll pass_llllrrrrrrllrrllrrrlrllrrrrrllrrrllr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x78f0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrllrrrll pass_llllrrrrrrllrrllrrrlrllrrrrrllrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e6f8e7c6c73603e1e3cd3401e39f61d8e87a39c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrllrrrl pass_llllrrrrrrllrrllrrrlrllrrrrrllrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrllrrl pass_llllrrrrrrllrrllrrrlrllrrrrrllrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrllrl pass_llllrrrrrrllrrllrrrlrllrrrrrllrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrllrrrrrlll pass_llllrrrrrrllrrllrrrlrllrrrrrllr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7e780fe3c03ce8e6b0e71cd07370e6e0d99b1ad1ad3607370e6c3669b1acd0e6c6b1b361b34d41e66c6cd0e6c7361b34d439b1cd1ab1b2cd03b87d1cd878e681f1cd1b360f8786b4d8d9a07c783b3636683b34d46e39a356074d98d668e69ac359b1b23669ac6b346ac359b1b269ab30d9b1b269ab31acd03e3c1d9b1b360766c6cd0dc7346cb07c70ecb0ea6b306d363668d58d9668d599a8d566a6878dc359a6a369b1b346ac3669a9a6acc39a69a6acc6ad0d669ac6b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1fc780fcc0f336366c1cd8e6c3669a873639a3658d9a6a687658e69a68e599ac0f3c1e6c6cd0766c6c8f1c6ac1f1c3b2c3b1acc1b363668d58d9663666c35666c6b40f8e1d9a6a1d58e69a61d8e8e6b06accd635a3669ac1b8e4d8d598d66c3666c6b0d69a6cd03e87c1b4d63668d9a6b07638e6c39c6b435a6c6cd0738d9a39a6c359a6a35a6c6cd1ab036599ac6b46b34d61aad46b4d8d9a31ab53346b34d4d3566359a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78fe3c0f8f0766c6cd03f1c1e636ac03f8e0ec6c3d8763607e60fb03b2d473639361ad3346d366359a03b87d874d878e681f1cd86e3683e1e1b34d6359b00fc3c1b99ac6cd81cd96c8e6c7361ab076c734366cb0dc6ac72cd06b4d3668cd598d68d599ac6b41e398e6c359a6a369b1b346ac365a99ab30e69a69ab31acd0d69a6b341cb9336358d666c6b0d5a8d69a6b261d63668d99ac39ac6b435a6c6cd0d669ac6b361b2d435a6c6cd1ab1b2cc0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrll pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7c7836cd8d90e6cd351cd8e4d83b4d1b3586cd3660d9a6a69b31acd1acd35839b1cd1ab1b34d4d1ab33586b3358d9a1b34d6359a0e69a69ac6b346b34d61acd8d91b34d8d9a3560
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ec3a70f1cc359a6b1acd839ac6cd1cd3586b34d439a6b1b361b2c6b34d4d0e6c7361b3351b34d9346cb34d60d9699a9ab46b34d60d69b1b346ac6cb31ab3346accd635a1ab5a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e39e583d8763a0f1c6b1b2c9ab3351accd635a0f34d1e38d587334d59874d98d6686ad359b03ac6cc6ccd87358d686b4d8d9a1acd358d66c36a0f473878e61b34d6359a1cd8d68da6c3669a8734d8d9a3563669a9a0da95ca6acb4d60
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7f8e07d80fc783b34d90ecb1cd343cc761d3580f98eac3a6b30e9c7341f0ec743d1d38359a6b1b346b34d603f0f81ba71cd1ccd81b9c6c6cd83c731cd86b363640ecd36473639a361cd3934d5986d8d663666c1ab4d6686ad4b4d58d669ac26b34d6359b0da8d5a6c91b3635a35a6c3669a8d66c6c9b0d9a6a69ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrllrrl pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrllrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrllrl pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrllrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrlll pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrllr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x73f8f03e3e0775874d986e39a03f87c07e1e0f336366c00ff0f80fc3c1e71cd1ccd80fc781f1e0ecd3501f703f8f00ee39b0e71b41b70e6c359a6b1acd81cd8e6c35a6c6cd0e69ac6cd86cb0766c6cd0e6c7361b2d0e6c7346ac6cb3403b1fc781f1c3b34d41f30ec6d01f98763687a3a6c0fb07d07563969a3599ac366b1ad00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrll pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x77c6c736079b1cd0f1e1b34d41bcd343ac73340fe3681b7581e3c366c6cc366c6cd1ab0d9b1b26c6acc3c71ab1b2cc6ccd80dbcd341cdd078e3563669a9a35666b0d99ac6cd076c72366ac3669acc3b1b31acd0d99b1ac6b4d80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1fe1e03f8db00e78758d9a3666b0e6b1ad07b0e9cc3c734359a6b1acd81e39b0dc6d0d69a6cd0d669ac6b361b2d078f0e69ac6cd0dc6c6cd86cd350d9b1b346ac6ccd4d03f43e06ec71cd8738da06e71cd1ccd60f1ce1e361ad3636681f1e0db36366839b34d91cd8e68d581b4d63668d669ac359a6c8d69b1b346ac359a6a69ab30d66c6c9a6acc6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f9bcd8e681cdd601e6f2d0739d0371e69c8f1c6ac399a6acc3b1b31acd806f39c3c7380f8e70f1cc1e3c39b1ad1b4d803fd83e807f87806cf3639b06f0d9b1b21cf0d99a8e69b26879a68f19b0e669b303f1e07c70ecb507cc3b1b41cd8e68d8d66a4d599a8d599ac6cd03e61d8da1e8e9b06cb534d6359a359a6b06d58e59a3599ac366b1ad0d69b1acd039e1d366359a39a6b07a39b0dc7343669ac6b341b8e68d9b0d66c6c8d9a6b1acd1ab00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrrlrl pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrrll pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7c3ec0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrrl pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrl pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrl pass_llllrrrrrrllrrllrrrlrllrrrrrlrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrlrll pass_llllrrrrrrllrrllrrrlrllrrrrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cdf1cfb0ec7583d874e01e3c7c731cd800f1cfb0ee1e6c720f61e63a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrlrl pass_llllrrrrrrllrrllrrrlrllrrrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrll pass_llllrrrrrrllrrllrrrlrllrrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1f983e83b2d1cd34d1cb34d61b4d6359a0f8e1d961d58d661d8e8e6c1ab3358d68d69b03b1d1cd61ce39a1b34d6359a1b33635a35a6c3669a83e1e1b34d6359a1ce368da6c3669a8734d63668d58d9a6a68359a6b1acd1b1ad3526accd46cb3358d9a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x763f8e0f31d583d874d80fb0ec6c3c73607d83e0da6b31acd1b34d603cf07c7346cd81f1b46cd83c786b363640ee39a1cd99a86cd58e59a1d63668d99ac1ab3358d68d69b0734e4d3566359a359a6b0d66c6c86b33635a35a6c3669a8d66c6c9b07358d68da6c3669a8d66c6c9ab0d9a6a69ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrrrlrllrrrrrrlllll pass_llllrrrrrrllrrllrrrlrllrrrrrrllllr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7e1f036cd8e69ac0dcd35a369b078e639b0d5a6c83b8e6c1cda6c6cd06cd9a6a39b1c9ab0395a6b3459b529acd353364d5a0e731e3986d46b4d9a26d358d9a38da91cd8e6c3658d9a6a635666a1b50f1b1cd86cd351b36364d86cd3534d61cd34d366359a1ab4d6686acb4d63669ac23cd346e3561ccd359874d98d6686b34d6359b072ccd63668d9a6b0d5a6a1acd358d66c3658d669a9a0
  decide +kernel
