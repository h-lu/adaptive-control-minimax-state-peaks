module

public import PeakReview.Proofs.BoxHigh.Part103

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7261 leaves, numbered 805699 through 812959 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1e6399b4e6c0d73639c1cd8dc359ad039dc781f18f19b3639b00d9a7361b46c9ad3668e391cd8dc35a6cd0d69b3470d9b1b361ad686b58c0da7361b1b26b35a38e46e3c35a6cd0d66b470d9b1cd1b51b5306b4e59ac0e7871b358d9b06cd6366c36b06cd8e6c35a6cc35a6a6c1ae6c6c39a71b334399ac6cd81b5a334da58d99a9b1b26ccd06d6334d963566c6c9acd0d66b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrllllllrllrlrl pass_llllrrrrrrllrlrrrrrlllrllllllrllrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrllllllrllrll pass_llllrrrrrrllrlrrrrrlllrllllllrllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1bb8c3a6b9b1cc0f1ba0e71c734d6366c1cd36366c359ad06cd8e63669a8d9a6a6c1b9b1b0e666ac366c6cd03c6734d8d9b06cd8e6c356b0736363666a3569b07998d99ac35b1b341ab5a38e4d963566c6c9acd03ccc6ccd586b636687368e6c1ab363668d66c3666c6cd06b36358d66c359b1b343566b1b34d80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7a39c39e0d59ab1cd36683566b1cd3661ad6839b1b346cd86b34d9b06b34d9b0da0f19ccd8e6c1b3639b0d9a6cc1cd8e3669a8d99a6b035ad1c726d4b1acd8d9a36a3693566c6c835ad1c726d2c6cd366368d93669a86b35a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1dc78371c6cd366c0f1c6cf1c8dc74c1b39a3c6c35a6b340f31ae6c73701b9b86e0e78786cd639a6c03669b361b51b526b4e59b0d8d91b39a39b835a6cd60d69b3586c39a6b1cd361ab5a1ab5a380d9a6cd86d1b49ad3668d8e473639c35a6cd835a6cd1b0d9ac6cd86b5a1ad68e06b4d9672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.r.l.r pass_llllrrrrrrllrlrrrrrlllrllllllrllrrlrl pass_llllrrrrrrllrlrrrrrlllrllllllrllrrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.r.l pass_llllrrrrrrllrlrrrrrlllrllllllrllrrll pass_llllrrrrrrllrlrrrrrlllrllllllrllrrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ae6f3073c0e6ec1b87c70e71b34e6c0e66ce68e6c1cd8e6c35a6cd03a6b9b1b81e7870dc66cd8d9b003719d35cdc39c0f38c6e339b1b1b3603791cdce38074dcdc3c0f8c73366c73603746ecc0e6e1b86cd639a6c1b358e69b0d6b41cd3639b0d669b343669b346d06b66c738366c731b34d43999ab1ab3600f31ade61d3734e0737406e6e87839e1c798d9b0db1ac37473600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.r pass_llllrrrrrrllrlrrrrrlllrllllllrllrrl pass_llllrrrrrrllrlrrrrrlllrllllllrllrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrlllrllllllrllrl pass_llllrrrrrrllrlrrrrrlllrllllllrllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrllllllrlll pass_llllrrrrrrllrlrrrrrlllrllllllrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4e59ac36364d66b471c8dac669b2c6b4d9a36364d59c721acd686b35a3872cd6359a6b0dac36b183572cd60
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4e59ac38d936b45c8d6b471a6d2c6b34d66c368da4d69a9b1b21acd686b35a386cb39636669ac36b0dac60
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x738e39b1b346cd839b1cc6cd86cd36366c0d9b1ce1b3636686cd8d98d99a0dcd8e1ce38d9a6a1ccd58d66c0d9a6c6b361ad36686b4d98e1b34d4d6359c1b34d4d58d59b0d9a6b0359b1b346b351acd4e1ab363661b334d6366c3669b072cd636669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1bc3b1ac3d1b83966b1ae34d60e59ac6cd3586d60da6a6cd1cd8d86b4d66c1ad359b0d839e1c734d9a366c1cd36366c35a6cd81b3639c366c6cc3669b26ad036b4669b2c6cd366c368d9359a9c720
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x771c3c66f0ec6ce0dd1ce80d6e8e7439e07a370e70d6c6c9acd1cd8d9a039b9e1e07c6396cd8e6c039d8758d9c1bb0e9b606cb396399c726ccd06cb39635c726b30dad06b6366359a3a6c6cd0d669acd60d9a6b361b41cdc370da6b1b34736360e6c6cd1ce361acd359b039c6c7361acd8d9a1b363668d69a80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.l.r pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrlrl pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.l pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrll pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d9c35c70f1c6d86d8c3cc6cdb06b69cc369b1b03966b1b68cd36583966b1b6334d961b58369cd86c6c9acd4e391ccd58d670d9a6b06b4e59ac1ad3966b0d837661d35b078dd07338da364d66c68d6c6cd1acd81b336364d99a369ac6cd835a6b3581b6358d9b0e6c734359a6b1b34d83669ac6b361acd680dac669b2c6b4d59ac368d935a6cd1c720dac669b2c6b4d66b0d8d9359ad1c721ab5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6e38e99e391bc3a6b03678e46e3a61ad3966b03761d35b0737981b334d963b1b2738e3906acd963b1b26ce390d66b40d73760e7a073760dc39a6cb1d35371c81cf4370f31b386b5b0db186eb83cc733603a6b86db0dc61bb0ec6b6072cd63671a6cb00d69cb3586c6c9acd68e391e34d963b1b26b636435a6cd0d66b470e59cb1ad8e3936586d686d68c0d69acd86c6c9ad68e391ccd963a678e4359ad0d5ad1c3966b1b334d961b586d6306b4e59ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.r pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrrl pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrl pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrl pass_llllrrrrrrllrlrrrrrlllrllllllrlrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrlllrllllllrlrll pass_llllrrrrrrllrlrrrrrlllrllllllrlrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b4b3658da6c6c6c9ad68e390d66b435ad1c3966c6d4ccd961b586d4c399acda1ab68e1cd8e70dac36b1879c6e0e71e1b58371c6b4d9b06b4e6c36072cd636b4669b2c1cb3636b19a6cb0dac1ad366c36364d66b471c8d9b1cd86b35a1acd68e1b358e69b0dac36b1835a72cd60d69cb3586c0e59ac6d6334d960
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b58cd3658d69cd86c6c9acd9a38e4359ad0d66b470e59ac6d68cd36586d61b58c371e1ad36686b4d9a386cd8e6c35ad0dad186b9b1cd839b1ce1ad6839b1b86cd366c1b34d9b0da072ce58d6b471c9b4b072cd635ad1c69b4b0dac1acd3672c368da4d69acd1c7239a7346e3b1b21ad396686b4d668d86cb39635c69b3435ad0d6b47035a6cb3960d69cb3586c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7a3771e039bc835cd8e781cd8de0d69b3581cf4370f1c9acc74e3b1b20f1a6ac6cec6c86b4d6681dc783c71b39a371d3503c66ec3a6b83c6e06ec3a6b0e6e0d9672c6cd3668035cd8dc1ce370d69b3606e3c39a6c6cf1c8366c6ce686b35a07c70e66cd8e6c0d7a39c39e07370e78359ac734d601ad366c36364d66b471c8d9b1e3986b4d6686b3668e1ab358e69b3435ad0dad180
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e38ddc70798e66cd8e6c07a39e71e00df1c1e635cd8e6c07a3771c06e38d66cd0d66d1c366c7361b5a1b58c35cd8dc1cd8dc36b41b8f0d9a6cd835a6cd86d00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrrrrrlllrllllllrlrrrrll pass_llllrrrrrrllrlrrrrrlllrllllllrlrrrrlr
