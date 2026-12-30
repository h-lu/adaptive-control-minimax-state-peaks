module

public import PeakReview.Proofs.BoxHigh.Part061

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7850 leaves, numbered 480086 through 487935 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1be30e9af1b1b80e6e83719d35b0e9b0dc73607368e6c371b0d66c6cd1b34d81e3639c3669ac6cd83669b1b361b3636606e71e0e71c6cd8d9a0d6cd346ccd3580e6738e6c3c6c1b8e6c39b0d9b1ac6b3607363c399b1b34366c6cd1b34d41dc63c66cd36435cb46b3606b363663669b0d66c6cd8359b1b346d43669b26ac6acd8366c6cc6ccd1ab361acd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrllrrlllrlrlrl pass_llllrrrrrrllrlrlrrrrllrrlllrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrllrrlllrlrll pass_llllrrrrrrllrlrlrrrrllrrlllrlrlr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x74de8e6e71c0e7a03cf0e1ce38f26b669a1b58d66c1bb0e9b00e7c706f1e0e71cdc371b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrllrrlllrlrl pass_llllrrrrrrllrlrlrrrrllrrlllrlrr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrllrrlllrll pass_llllrrrrrrllrlrlrrrrllrrlllrlr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6ee30e9adc6c7380f1bc839e1c76358d9a371cd074d639a371cd0d669acd81b8e639c3669b1b360d66c6cd1ad3506e6c6e0e71e1b363660e66ccd1b2d3603c674d8e68dc6c1ce39a3c6c359a6b36078d8dc359b1b34366c6cd1acd41b9c70e719b34d435ab1ab3606b34d66c368da4d69a9c723669b26ac6ace1b34d603ce31b8cd9a6a1ad58d66c1cdb0e9ac1b34d93563566c3669ac359a6b1b3606cd34d58d66c3669b0d9a6b1b3436669ac6cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6e8e7660e7a0e66d86d26d336364758d9b0d69ac0d6d1b49acd8e47635a369b06b4d966b03b1ad86d361b8e6c1b334d63669ac1acd358d9a6c359ad03c673639b0f1b06e39b0f1b0d9a6b1acd81cd8f0d66c6cd0d9b1b346cd350359a6cb3586c6c9acd68e391b34d63666c35a6cd0d66cd1c3669a9b1b3035a6b3586c6c9acd68e391b34d8d9b0d66b4359ac70d99a6c6cc1ad3966a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x734e6371d8d435a6b3435a6b3470d9672c6e3936586d686d630f1bc1cdd06ace58f1c9acd06ce58f1c9acd0d6b41d8d98d668e71cd0d669acd60d69acd86c0e59ac6b5a334d960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x79e878371e1cd39a371d8d903c71bb0f386ce0dd874d6d01bb0ec6ce0f46ec0d9672c6b8e4da6603cc7337473c1cdd806b9ba1b839ba1e1d8d98d69a8e6c73600f1c9acd1b8ec6c86b4d6686b4d668e1b2ce58e671c9b4cd0d6b436b461bb0e9ae0e6eb03659cb1ad8d93599a0d9672c78e4d99a1ad683b1b31b36351d35a39b06b34d59ac1acd359ac3680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrllrrlllrrllrrl pass_llllrrrrrrllrlrlrrrrllrrlllrrllrrr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrllrrlllrrllrl pass_llllrrrrrrllrlrlrrrrllrrlllrrllrr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrllrrlllrrlll pass_llllrrrrrrllrlrlrrrrllrrlllrrllr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1fe307c0fa19f1c3c66cd8d9d340e66f0e9ac39bb01e39c39bb03966b1e34d9603a6b9bc1cf406e7870e71c74d4d9a371cd003974d7a375839e03cf0e1b8ce9ad1cd86e39a03e61cdce3c01cf3743703e31e339c7361e3603d1cee3039bb0738768d93671c8e9ac736076364d668e9ac7360d69acd6074d8e6c371b0d669ac6cd360d99ac6b361ab5a06b71cd1cd8371cc7386ccd8d9b039c71b363661b34d935600e9bf1874dcd8f01cdd01e6e87837871f18e66ccd0dac6b360dd874d600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrllrrlllrrll pass_llllrrrrrrllrlrlrrrrllrrlllrrlr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1f18f19cdcf43c0f8c72dc73473603746f8c035e8df1839c1e374370dcd8f0738e366c6cc1cb6668d99a6b074d6b0ec6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7c6396f30e9ada683c6e80dcdd0f073c3c3ac6cd86b4d61ce39b00ddc61d35e363700df1c1d35ad3981e37606e38dac36b18d69cd1b1b235cd346d34d86cd8d981ccdb0db18da731b1b236cc6b361ad8d60d669b2cd606e663999ac35b1b30e9b47360d59c726b31acd8d9a0d99a6b1acd8d61acd6681ce33a6b46cd86e39a0e9ad1cd86e3986b34d9a3669b0371b1ce1b34d8d9b06ccd8d9b0d9a6c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1bd0f0ee31e33771e07c6399ad39a06e8e75806b746ecc1cf03c6ec1b86b9a68e699ab0d9b1b343a6b473601cdcf0e0f31adc73473600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrllrrlllrrrlrll pass_llllrrrrrrllrlrlrrrrllrrlllrrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f473cf43701cf40dee381f41ae6ec1b839e86e1e3936668e9b8763640dc7874d6d0ecd86ce38376707c6399b68073b0ece1ce383798798d6d80d9672c738e3936d19a03e3878cdd8798e6707a39d601add1ceb073c0f46ec1ce1ad68d698d66c6c8ec6b46cd800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrllrrlllrrrlrl pass_llllrrrrrrllrlrlrrrrllrrlllrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrllrrlllrrrll pass_llllrrrrrrllrlrlrrrrllrrlllrrrlr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1fe183e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrllrrlllrrrl pass_llllrrrrrrllrlrlrrrrllrrlllrrrr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrllrrlllrrl pass_llllrrrrrrllrlrlrrrrllrrlllrrr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrllrrlllrl pass_llllrrrrrrllrlrlrrrrllrrlllrr

theorem pass_llllrrrrrrllrlrlrrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrllrrllll pass_llllrrrrrrllrlrlrrrrllrrlllr

theorem pass_llllrrrrrrllrlrlrrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7f430ec7f1f30781f18f19d36b0ec6b43746e01ec3b1b39b1cd800f7079f03ee0f3c1b39a683e61d8d9a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrllrrlll pass_llllrrrrrrllrlrlrrrrllrrllr

theorem pass_llllrrrrrrllrlrlrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7f1f3d0f01f601fb07d80f87c1f18f19cf3c383c9adc7387380f1bcc035e379837073743c3738e1ce3366c6cd06b669a3669a6ac1d36b0ec6b403b1b9c6e06cdc73703c6e1ba39b0e71b34007f60fb803be70373e3807d83ec0ec6ce6e1cd81b39b1cd836c7361cd36366c079e0dc73639b039c6cd8d4734d365800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrllrrll pass_llllrrrrrrllrlrlrrrrllrrlr

theorem pass_llllrrrrrrllrlrlrrrrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1efe8780fa03f60fb01f0f83e31cce9e71b81dc63c66cd8d9b01ba39e71806b746ee3073c0f1bcc1ce1ae6c73839b1b86cd3643c66ccd1ab360e9ad61d358076373c37036e36e078f0dc7361b8d800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1f47b8e06f6037e381f41e71b839c786b36683c71b36366c1b3639b0dac0f31ccd9b1cd81ae6c737039b1cf06b4d9ac00fa1c7c70e66ce68f1b80d7a3760e6e81cdd839e0e66cb1d8d9359a03a6e6e86e07c6399ce39a39b00798d9cd8e6c0d73783707370dc3672c74d4e680ddc7074d6e3639c036731cdc1ad366b06b4d9ac361b3658e9a9b3435ad0d6b461cf43c39a6ac7339a0e69b1b3986ad68371cc7361acd366c1acd3668da00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f71b81dc783c71ad366c07e383cc6b9b1cd803dc1e635b4e6c07a3e6c6e01cf0dac36c635a6cd86c6c8e66cd39b06b4e6c361cd8e70d66b4359ad1c03d1d3cd8e701bf1c078cd9b1cd8366c7361ab5a0f1b1cf06b34d9ab06cd366b0da0f370dc1cf0dc366b1b3606e38e99e391bc3b1a83678e46f0e9a86b4e59a01ae6c7360e6c7386b5a0e6c6e1b34d9b06cd366c3683b8f06e38d9a6cd81ccd9cd1e360d9cd1cd86b4d6680d5ad1c726d2c6cd8d9b0da8da935a6b346c6c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrllrrrllrllll pass_llllrrrrrrllrlrlrrrrllrrrllrlllr

theorem pass_llllrrrrrrllrlrlrrrrllrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7dee3c07e600ff0c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrllrrrllrlll pass_llllrrrrrrllrlrlrrrrllrrrllrllr

theorem pass_llllrrrrrrllrlrlrrrrllrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f474fe383cc6bc6c737600f46ee3c006f7cc1e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrllrrrllrll pass_llllrrrrrrllrlrlrrrrllrrrllrlr

theorem pass_llllrrrrrrllrlrlrrrrllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1fce0f31e761e6c371c1f383e3c1ce35ad003d1fe30f26b9a7380e7b8e000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrllrrrllrl pass_llllrrrrrrllrlrlrrrrllrrrllrr

theorem pass_llllrrrrrrllrlrlrrrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrllrrrlll pass_llllrrrrrrllrlrlrrrrllrrrllr

theorem pass_llllrrrrrrllrlrlrrrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrllrrrll pass_llllrrrrrrllrlrlrrrrllrrrlr

theorem pass_llllrrrrrrllrlrlrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrllrrrl pass_llllrrrrrrllrlrlrrrrllrrrr

theorem pass_llllrrrrrrllrlrlrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrllrrl pass_llllrrrrrrllrlrlrrrrllrrr

theorem pass_llllrrrrrrllrlrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrllrl pass_llllrrrrrrllrlrlrrrrllrr

theorem pass_llllrrrrrrllrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlll pass_llllrrrrrrllrlrlrrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1d8d9ac35a6b0e69b0d669ac6b1b2359a6b1ac6c9acd30d6666a6ad0
  decide +kernel
