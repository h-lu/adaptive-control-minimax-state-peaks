module

public import PeakReview.Proofs.BoxHigh.Part053

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7401 leaves, numbered 418533 through 425933 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d35e3639c0f38e1b8cd9b1b340de4736b0371cd87361b34d6366c1b34d8d9b0d9b1b306cd8d9a3669a8d99a9ac1e33669a8d9a69ab0d66c6cd039b1b86cd36366c1cd36366c3669b21b3639a36668d5a6c1ad9a68e669ac359b1b306cd36635635670d9a6b0d669ac6cd80d6cd34734d3561acd8d9a1d8d68d9b06acd8d98d66c359b1b341acd358d9b0d66c6b0d9a6b1acd80e6e878763668d66c39b1cd07635a366c371cd0d66c6b1b33606e39a39b0d9a6c6cd83666c6cd1b34d40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1dc63c673738f03cc6b66c7303746ec035e8dd839c1cdd0dc37331cccd86b63661d35a39b00e79e1c1e4d6e398e700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrl pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrrlrll pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1e787839c67935ba39e660e7a0373c3c1ce33a6b61b4d61b8e6c037c61d37363c00d9bcc3a6e6c780e6e81ba39dc60e6e0d6e39b0e6c1b8dc39c3669ac6cd81ce38d9b1b34366c6cd1b34d41f18e5b34d0dac6b3600ee1b39ba1cde01b8e6ec1b39c0e6e1cdc1e36c39a6b0e9b1b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrlrl pass_llllrrrrrrllrlrlrrrrlllrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrrll pass_llllrrrrrrllrlrlrrrrlllrlrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6e33a6b1cd86e360e9b1cd1b8d86cd36359b0371b1ce1acd8d9a1acd8d9a36668373638738e3669a86b563566c0d9a6b1acd86b34d986cd8d98d86ccd4d63661b34d4d58d668d99b03669b1b361b34d91b34d4d86cb4d8d9a1b335358d9a359b06cb358d669b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x73ce383c9ad5a0f46ec0e6c786b586b531b334d8d91ad6359a3666c0dc66b51ad4c6acd8d91b63668d66c1acd3566b036b1b346b361d3639a1acd35a3669b06b34d98d9a6c359ad039c674d63668dc6c1cd8e68d9b0d9a6c6cd81b3639c359b1b30d9b1b31b2c0d5a6acd61b1b26b35a38e46cd36359b0d5a8d66a70d969b1b20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x79c70f19d35cd8dc0ee31e33666a0dd1cec035ba39d839e078dd839c35ac6b361b34d874d636680e6e78781e635b8d8e6c03cc6b66c73606e6c70e71c6b4d41bcc3a6b606cd8e6c36a36b135a6a6c6c8e666ac6acd86cd3581cd8e70dac36b18d9a6a6c6c8e66ac6acd86cd35835a6cb3581cb563566c3669ac3a6b1b360d99a6b1b34d60d99a6b1b34d61ab5a078dc370da6b1b361cd8d83a6b1b34736361b34d6359b039c6c7361acd8d9a1acd8d9a366680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrlllrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrllll pass_llllrrrrrrllrlrlrrrrlllrlrrrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ab4d9672c36364d66b471c8d59c726ad1acd8d9a1acd686b3568e1acd8d9a36a36a435a72cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d9672c36364d5ad19c8d5a9c726cb1b34d36686ad686ad68c6b36366c368da90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ee30e9ad99a0f1ba0e71c6cd8d9a1b363668d6686cd34d58d6686b58d66c3669ac0f19b363661b34e4d587334d8d9a1d6359a35a6c1ab4e3935636669b340eb1acd86b4d61cd8e6c1b34d8d9a3669ac1acd8d9a3669b0d66c6cd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ba39c39c359a6b1cd360d669ac73361acd6839a6c6cd86cd3661b34d4d83c66cd8e686cd8e6365a1cccd63668359ad1c726cb1b334d8d936668359ad1c726cb1ab36364d6686b35a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6e6f06e0e786e1b396399b0371c74d4ec6c8dd1cd81b3b1a8dd1cd835a6acd603e31ccd9cd1e3606f1b1b839c78734d8d9b00d9cb1e34d586d61b589ad3566b0d8d91b39a371b0d69acd835a6b361b0d9a6c6cd86ad61acd4e0366b1b3686d61b58c6b4d66b0d8d91b8e68e6c3569b360d669b361b0d9b1b346b351acd4e06b4d9672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlrrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrll pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x738e3935b4668d6b686b631ccdc368da435a6b3435a6b3470d9672c6b4d9a38e4dad19a1b586d68c3b3c1b38da1e38d69b3435a73470798d9b4e6835cd8e70736370d6b406d2ce58d69cd1c726b5a3341b4b396369cd1c726b5a33436b41cd8e6c36b435ad18d9a6cd1b1b23719b34d91b34d361ad363660d5a6cb358359a6cb3586c0e59a6d62cd960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b398e3936b16371c6d61b5a26b4e6c36364359ad0d66ad1c3659cb1acd68e3936b161b51b588d9b4e6c1cd39b0d8736370d66b4359ad1c1e71b8371e1acd9a0f19b36366c1b3639b0dac06cb396359ad1c726d62c1b2ce58d69b3471c9b58b436b06cd8d9b0dac36b135a6b361b1b239b1ce1ad36686ad3668d86cd35356359835a6cb35835a6cb3586c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6cf473ce3701cde6039be381cdd06e69b8399b86d0dc786b4d9a1ad3668e0f8e1e38d69b341cb66c7360e6c7386d68039ba1e1dc783c66cd8d9b40d6ce68e6c1b8e639c35a6cd80e9bc6c6e07718f19b34d01f18e66cd8e6c0d78d8e707363c3669b340e79c7074d6ccd0366c6ce61b586d68c6ad366c36364738f0d9a6cc3669b31b0d99a6b1b300
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e38e9da6c1dc78371c6d606f8e0f31b39a73600dd9c1f1c399b681bcc3a6b9a6e01b38e3936b4668e66da1ada31cd39b0d8d9037987635cd8e6c078ddc78078e35a6cd835a7361b0e6c7361acd686b35a3835cd8e6c1cd8dc359ad073c370d9ac73360d9b1b3686d601cce69cd839a7361b0e6c6e1acd9a1ad3668e0f38dc1b8f0d69b341e38d9b1b39a0d9b1b3986d680d9672c6b3668e3936b1680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrrrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrlll pass_llllrrrrrrllrlrlrrrrlllrlrrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e7a1e0e7871f18d6f8c3a6d60e6e80dcdd0f073c38ec6cd1acd8738e680ddc61d35cd8dc00e66f8c3a6e6c6e039ba06e8e79c60e78399b8e68e6c1b8e68e70d9a6c6cd81ce3c366c6cc3669b26ac1dc63c66ccd0d6b1acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ba375839e0d6cd346cd34d586b363668763668d9b035ccd1cccd61b363661d35a39b06b38d3668d66c6cc0e9ad1cd86e3986b363668d9a6c1acd8d63666c359b1b340
  decide +kernel
