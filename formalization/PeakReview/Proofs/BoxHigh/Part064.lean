module

public import PeakReview.Proofs.BoxHigh.Part063

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7901 leaves, numbered 495864 through 503764 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x738e366c6cc366c6cc6ac365a6c6cc35ac6b346cd35835699cc6b46ccd8d683566c6cc6cd86b3636686b4d3666c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6e78783719d35a366c371cd035b8e68e6c1b8d8e70d9a6c6cd80e9b9b1b81f18e66ccd03b1b346b361ce39a1acd8d98d9a6c1acd8d63669b0d66c6cd06cd36366c365b23669a9b073639c366c6cc366c6cc6ac3666a6b1b340e9b1cd86e3986cd8d6359b06cd8d6359b0d66c6cd06b363668d9a6a3669a9ab0738e3669b23669a9ab0d969b1b341acd8d9a35a8d5a635666c8d59b1b31acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrlrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x737330f31ad83746e0e69a6ac6acd86ccd61ad358d9b03666ac6acd86cd3586d358d9a1b3363668d9a6b0369ac6cd1cd8d86b4d359b06cd358d66c365b20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1cce71cd1e3703761cd873706ccd8d6366b1ad039b1e1acb698734d371b0da83ce3878ce6c6c6cd81ad9a73839b1b1b2d40d69a6cd361b51b2d64c7334736358d9b0d96c8d669b346d0da99b035b1acc733474d636686b4d3669b06b36358d9a6c356c86b2d6638da98738d8e6c359b1b34359b1b346cb43669a9b1acc1d4b34d5a66c9ad035726731ad1ace356636686b2d646b4d399a6b0ea0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1add1cf3c381cf40f1be307386b746ec1cf039ba1b86d8d9a3666c3a6c7340dc6736368dc6c1ce39a39b0d69a6b3603cc6b66c73606e6c70e71c6cd3500dc67935b2e60db1acc379874db01d37363c0f31ccd5a0dd1bb039b1ce1ab646b2d9a386ccd86b563566c3666c03e31ade61d36c1cdc06e6e1e0e7871d358d9b0e71b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1e635ba39b0e6c0d9cd8e6c1ce36c3699b340ee1b39b1cd81b39b1cd0e6c731b2c0e71cd1e361acb5a686cd358e69b0d5a86ad933661cd8d9b0d9a6a3669a9ab0d9699b303d1b87386b36358e66c1b36358d9b0d66c6cd0734d8d9a356a3666a6c1b8db0d9a6a3669a9ab0d966c6cd06b2d9a38d5a635a35669ac6cd039cd1b46cb64c6cd1cd34d63598e6686b4b5a686ccd8d6359b1ac356a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6ad93398d68e5cc66b531ad0d5ac8d69a6cd3618
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cd39c36a365b26399a396cb91b34e70da86b3398355b34d836a5a6a6cb64cda98d687543596b31c6d48ecc78cd5b21acda61ceb0e9ac1b4cd8d63599ac6b41b34e63635663668d669ac6cd835a69ad341ad34d9a6c36a365ac98356ad64b9350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x73c3c3b1b386cd1cdb0e6c0f26b65c86e35986f30e9b81b4cd358d666d4c6b40dc6d1cd86b2d6986cd3639b1ac35a835ba370e781cdd0dc36d1cb31b3474d6c39b01b8cda69b360e71b478d86cb59035a69b34d871d649cb1acd8d639b31ad0d5ac8d69a6cd3470da99a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrlrlrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrlrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrlrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrlrll pass_llllrrrrrrllrlrlrrrrlrlrlllrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ce6e1cdd80dc737074dcdc3c0de3c1ce366c6cd039bc781bc6c3c71ab00e6e1cde078de37039b91ce36a0ec6ce69a1b358d6681cee0dce1b8e5a0e6e61b636683c786cd364734d93561b2d33661cd358d9a359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x737436c3ce386e3365b341ad8d7261d37363c0ec6ce03e31adc6d1cd81b99c39c71ab641be30ec6ce5cc073363c6c356c8d65ad3470d99b0e719b2d91cd34d9b0da86ad33980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x72ddc61d35ba370e78078de603747373c3c073741e33a6e6c781d8e5ad06e8dd6037c61d35cd8e701e3741ce38da69b360e6c6c6e361b2d64365cc71ad4c378d8dc1cd8f0da69cd3607336a365cc700f1b86e1b36635a39ac7341d63670d66c39d61cd60d9a69ccd3580f3c386e33a6b66c7307963666c1bb0e9b01ade1cd1cdc0dd1b87386b398d639b1ac00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrlrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrlrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrll pass_llllrrrrrrllrlrlrrrrlrlrlllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1e71c3c66cd350d6ac6b360e761d3583669a9ab1ab346cd361b34d636683669a6ac6b346ccd86cd358d9a1acd3668d9a6c0d9a6b1b346cd8d61b34d8d66c1b34d8d66c3669a8371b87386cd358d9b06cd358d9b0d9b1b306cd8d9a3666a3666a6c0d669ad1b34d86b5a1acd68c6cd364e3646cd8d98d58d59b0d9a6b0359a6cd1b34d86b4d9a1ad3668e1b34d4d8d646cd8d93563566c3669ac1cad3659ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b58b3658d669acd871b26b353390
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e71c3719b33435ab1acd0e9b61d35836669b1b31acd1b3363668365a6c6cc6b361b33636686b35359b03666c6cd1b34d61b34d8d9a1b34d8d9a35a6a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1cdd839e8359c9b2c76364d6683c726cb4763536686ad683a6b46cd86e39a1acd4d9a6c1ab358d9a6c36a0f19cd8e68d9b06e39a39b0d66c6cd81cd8dc366c6cc366c6cc6ac0d6b45a6d2c6b34d9b0d8da4d59c720d66ad19c9b58b1acd8d9a36a36a4d59c6c86b5a0d9a6c6cd86b4d46b4d4e1b2d363661b334d8d9a3666c1cb34d59ac1b2cd4d669ac360
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ccd9b1b34366c7346ccd439a66ac6acd0eb1b361ad3583666a6c6c9acd1b33636683666a6c6cc6b346ccd8d9a1ad359b03669ac6cd1b34d61b34d8d9a1b34d8d9a356a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x798d9b0d6b686d363839d987635b03966a6b4cd36583659cb1b338e4d961b43666c6c9b3351b4d636686b4d6686b4d66c383746e1cf06b4d4d9a39b1ac1b4d4d9a39a6c35a6b341cd8d8d9b0d66c6cd0d66c6cd1ac0d9672c6b4d668e3936960da9672c6ad366c38d93566686d43669ac6b361ad46ad4c6ccd4d8d91b34d4d6359a3666c1ad3566b06ad3566b0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6b7473ccc1cf03c6f306e1ad9b1cc39b1b1b3350e66ac6acd0ec6b61b4d603719d35b0e9ac371cd81cdb0e9ac371b83669b1b346cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6ee30e9af1b1ce03c6f20e7871d358d9b0e71b074d639b0dc6c3669ac6b3606e3639b0d66c6cd0d66c6cd1b3341ae6c730e6c71b34d4399ab1ab360399ce39a3c6c1b8e68e6c3669b1acd81cd8f0d66c6cd0d9b1b346cb41e71c3c66cd350d6ac6b3606cd36359b0d66a35a6c9c36669b1b23669a9ac6b346ccd80
  decide +kernel
