module

public import PeakReview.Proofs.BoxHigh.Part006

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7663 leaves, numbered 54364 through 62026 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cce761d361e360dd1cd87361acd8d9a39a6c0e6c7361cd36366c1cd363668d9a6c839e1b36366c1cd8d9b0d9b1b21b36364d99a3659b03669ac6cd1b363586cd36359b06cd36366c356a1b3636636668d966c1acd8d98d99a365a6b0d669ac0d66c6cc734d86ccd8d9a1acd8d9a35a86cd353563566c1b34d4d963566c3669ac1ab5334d963669a9b340d9b1b26cb46acd86cd3586cd358d9a1acd358d9a366c6c1b34d63668d9a6c359a6cc0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b363663666a365a6c359b1ac359b1b346b360d966ac6b34d9a0d966b1b34d61ad68359b1ac6ccd86b34d9a1acd3668da0d66c6cd1cd361b34d8d9b06b363668d9a6a1b34d4d963566c0d6b4669b4b1b34d936364d99a0d6b4669b2c6cd3536364d99a1ab5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cb34da666cb0da8da4d69acd1b1b235a6cc6c6c9b3346b36358d6686b4d6686b4d668d86b358d66c35ad0d6b460d69b2cd60
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cb358dad19a6cb0da8da935a72cd1b1b2359a6cd86d1b26b34e391b34d4d58d670d9a6c1ad3966b06b4d66a361acd358d9a6c35ad0d6b460
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7a39b9c70378396e39a39b06cd8e70d9a6cd81ce38d9b1b30d9a6a6ac1dc63c66ccd0d6b1b340d6cd8e7073639c35a6cd06e33669a8d99a6b0798d6ac36c6cd06b4d9a36364d59c723566c6cc6b3603a6b561b636686e8e6c1ab363668d66c359b1b341acd8d9a359b0d66c6cc3566b1b34d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x73d0f0ec726b3473639a0f1c9acd1b8e686b4d668371cd1cd86b36359b06b36366c35ac0d78d8e70736370d9b1b341b8cd9a6a36669ab035a6b361b1b26ad68e391acd8d9a359a8d5a9c3566c6c835a6b346c726b538d1b3636635a359c359b1a86b4e59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x798d73639b03e3639ba0736378359a7335603e6e1b81dc63c67339a371b00d9b1cd86b35a1acd68e1acd639a6cb0dac36b187370dc3672c78d358366b1cd361b583a6a7346e3986b4d66c1ad359b0d80db1ce1ab5a1ad68e1b34d9ac36a3691b8f0d9ac6cd83669b361b50d9cd1cd86b4d9a1ad3668d81cb358dac669b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrlrrlrrrlrlrrrrrl pass_llllrrrrrrllrlrlrlrrlrrrlrlrrrrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrlrrlrrrlrlrrrrl pass_llllrrrrrrllrlrlrlrrlrrrlrlrrrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrlrrlrrrlrlrrrl pass_llllrrrrrrllrlrlrlrrlrrrlrlrrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrlrrlrrrlrlrrl pass_llllrrrrrrllrlrlrlrrlrrrlrlrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrlrrlrrrlrlrl pass_llllrrrrrrllrlrlrlrrlrrrlrlrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l pass_llllrrrrrrllrlrlrlrrlrrrlrll pass_llllrrrrrrllrlrlrlrrlrrrlrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f61d8dcd8e6c07b0ee1b39a680f1cf8f01e39e606bc7387360f1b87386cd8d6366c0e71b86cd8d9a1b363663669a839cd8e6878d8d9a6a1cd34d58d59b00f1e373078e6d06ce6c734371cd1b34d439a69ab1ab360d9ac6b361ad3581f1c399b2d0d9ac6cd0db1b346b360d9a6a6ac6b361b34d86cd363580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x733b1ad61b636687a39b039b61d361e39b06cd8d6366c359b1b303c7361b86b3636639a6c1b36358d9b0d99b1b340f8d8f06e3c39a6c6cd81ce366c6cc3669a6cb03566c6cd1acd86b4d8d9a1b2cd63669ac1acd63669b0dac1b34d8d9b0d9a6cd0d69b31b06cd36366c359b1b34366c6cc6b3436669ab1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f430e9af47361cd80f1cf8f00de871b9c7839c71b34d90e5b2d1ab360e9b58763581dc6399b33435ac6cd839b61d3583669a9ab1acd86cd3586cd358d9b01cec3a6b0f1b83669ac6cd86cd8d60d9a6c6cd1b36361b36358d66c06b746e1cd83c6e1b86cd8d6366c0dc6d8733636686cd8d9a3669a80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrlrrlrrrlrrrll pass_llllrrrrrrllrlrlrlrrlrrrlrrrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1be60e373637073638d69a8733563566c1d35b0e9ac0ee386cd6686b58d9a1d36c3a6c1acd4e3936668d9a6b1b340e6d874d878dc1b34d6366c366c6b06b363668d9a6c359b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ec3ce1b39b80f473b63700dc6b686d8c6d39b0d8d91ccd9a6cd8369cd86d0e6c7361ad36686b35a380db8731b8d8d91e6e0dc6c39c6ad61ad381acd3659cb035cd8e6c1b8dc35ad06e38d9a6cc3669a9b0771c399b33435ac6cd81acd68e393699a3669a9b1b31b34d41ad68e34d96359b1b26b3435a6b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrlrrlrrrlrrrrlll pass_llllrrrrrrllrlrlrlrrlrrrlrrrrllr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1fd83ec03f983e81f0e3cc6cdb06cd9a366c1d8d6b0db1b3403fa1874de8e6c3c700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrlrrlrrrlrrrrll pass_llllrrrrrrllrlrlrlrrlrrrlrrrrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7cc7e6e0771f03c786cd366c07e383cc6b66c736007f870798d6e3639c07a3f180f91cf363701bd078ce69ac6cd839a6c7361acd683c6c7386b3636686cd8d9a36a0dcd8f0738e3669a8733563566c01fa3dc60f80f8c733a6b61d8d61b8dc00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrlrrlrrrlrrrrl pass_llllrrrrrrllrlrlrlrrlrrrlrrrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrlrrlrrrlrrrl pass_llllrrrrrrllrlrlrlrrlrrrlrrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrlrrlrrrlrrl pass_llllrrrrrrllrlrlrlrrlrrrlrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrlrrlrrrlrl pass_llllrrrrrrllrlrlrlrrlrrrlrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrlrrlrrrll pass_llllrrrrrrllrlrlrlrrlrrrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6ec68f61d8d7039669b8cd36583669ace586d43671c9b4cc6b6c36c6369b1b1b21ad359a1acd668e0f474eb606f607336364d6c71a36cd86b63873363641b6364db19a3ae1b386b636435a72cd07663666c35b1b30e6d1cd83659ac6b34d983659ac6b34d61b580da9672c6b4e59a38d935ac668369672c6b4d668e3936b19a1ad60e59ac6b38d3586d61b531ad359a363646b34d98d9a6c35a6cd0d69b346c3669a9ab1acc1ab4d966b06ad3659ac360
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b8d8d935b4668e6e1ab5a1ada386cd359cb0da3690d69cb3435a72cd1b0d9672c6b35a38e4da9986d61ad630
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrlrrlrrrrlll pass_llllrrrrrrllrlrlrlrrlrrrrllr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7f0c3a7d1cd878e03c7e380fb071d9b0e71c399b46cc3cc6b61b4d6076370d6c6c8e9b61d360e59b1b334d6074db0e9b0f1ce0d9a6a6cd1b36358359a6cd1b34d86b4d6681adc7361cd83c7361ce1b34d6366c0e71e1b3636686cd8d98d9a6a03e3b1a3d1cd81b8de0d9a6b3581e39c370d9a6b1b34d8399ac6cd86b35a07c731e0dc6734d8d9b0399b36364734d356072cd3659ac36a36935a6cd1c723669b1b361ad36686b4d98d86ccd358d980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7d9b9e01f1d3b06f6700f87d81e34d963b1b31cce3901ef703e80fd0c7c33cc6cd86b635873a39b003d879c3cdcc07cc3a7c73478e601ce369cd60e6e1b436c73371c86b35a1acd68e0f87c1e34d99a3b1b31ad8d41b639c74d0d69acd074dc3a6b0f1cd83659ac6cd3583966c6cd361b500
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrlrrlrrrrlrll pass_llllrrrrrrllrlrlrlrrlrrrrlrlr
