module

public import PeakReview.Proofs.BoxHigh.Part104

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7993 leaves, numbered 812960 through 820952 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6f983c3ce3c1b8f0dac1e38d69cd835a7361b0798d6d39b035cd8dc1ce370d66b403b386ce3687335a7360d69cd1b074d6d3703ce3c1b8f0d5ad01b58ccd96369ce1b1b26b35a38e40e9ae6c7381e6c6e0e71e1b36366c06ee383cc7336731cdc01cd8e6c359ad0d66b470d9ac73361b586d630dc71b36366c1b36366c36b06ce68e6f035a6ce5835a6cd61b01cd8dc35ad0d6b470d9a6cd86d61b48f1c6cd8e6c1b34e6c36b073639b835a6cd60d69b361b03966b1b58cd36580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r.r.r pass_llllrrrrrrllrlrrrrrlllrllllllrlrrrrl pass_llllrrrrrrllrlrrrrrlllrllllllrlrrrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r.r pass_llllrrrrrrllrlrrrrrlllrllllllrlrrrl pass_llllrrrrrrllrlrrrrrlllrllllllrlrrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.r pass_llllrrrrrrllrlrrrrrlllrllllllrlrrl pass_llllrrrrrrllrlrrrrrlllrllllllrlrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrllllllrlrl pass_llllrrrrrrllrlrrrrrlllrllllllrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrllllllrll pass_llllrrrrrrllrlrrrrrlllrllllllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1cce9af1bcc1b81dc63c6736c3a6c371b806e8e6e71c039b9e8781f18e5b8e6c39b01e8df181cdd0f0dccc7333561ad8d9a1d368e9b03b31b361ad8d61ce8e6c1acd8d98d66c359b1b340e747361e361acd8d9a3669b06b363663669b0d9a6c6cd80d6e370e7078d8dc3669b1b3606e3366c6cd0d9b1b31b33500
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1df8c1f03f21c79e878371e1d35b4e703736370738dc359ad03771c1e4d6cd8e600f19bb8c3a6b66c7303c6ec06f8c3a6b9a6c0e6e83719b36366c1b34e6c36b0736398d66a3569b06e663999ab0d6c6cd00e9af46ec1ce079c63719d368e6c371cc00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrrlllrllllllrrll pass_llllrrrrrrllrlrrrrrlllrllllllrrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d35cd8e780dcf0e1ce38e69ac6cd80df1874dcd8e03c731cdc1acd8e66b06b34d9ac36a1cd366366c35a6cd835a6cd1b078ce69b1b360e66c7361ad366839b1b1b34d46ccd3580e6c73c1b34d9ac1ad366c368734d8d9b0d69b3435a6cc7073366c7360d9b1cc6b4d43999ab1ab3606d2cd9635a6cc6c6c9b38d035b3639b06cd8e63669a87338d99a3566c1e6366b0d6c6cd06cd8d98d66a35a70d66c6cc3566c6cd1acd81b34d4d63670d9a6a366c6b1b360e59b1b33580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x74d4f1c8dd874d60d9a6cb3960d69cb3586d0d9c69ab1b34d9a1ad359a1acd68e0f1b87386b34d9a39b1ac1b34d639a6c35a6b341cd8d8d9b0d66c6cd0d9b1b346b5036966cb1ad359a36364d6a71c83659cb1ad3668e39369c686b5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x73366c7360e6c7361acd6839b86e1b39639a7306cd639a6c36b40ee3c1b8e366c6ce6078cdc763647a39c0d9d3473706cd3566b00d69b346c726b5a38e46cd8d9cd0d6b435ad1c359a6acd61b51b48359ad1c726d63346cd8d9b0dad0dac635a6cd61b46c86b4e59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrllllllrrrlllrl pass_llllrrrrrrllrlrrrrrlllrllllllrrrlllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrllllllrrrllll pass_llllrrrrrrllrlrrrrrlllrllllllrrrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7c70f19d35cd8dc0ee31e3399b1b3603747373300d6e8e799839e07a3760e7835cd8e61cd36366686ccd6366c1d35b0da6b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1f9874d7370dc073e603d1f38f01bd06b9b1ce0e6c7386b5a0e71b86cd8d9b06cd366c36b03b8e1e38d9b1b3607336734737039b1cd86b4d9ac00de878771e0dc71d33c7237874d60396ec3a6d0e6e06e8e6c39e0d99a6b1cd36603a6b9b86e07718f19cd3639b007718f19b398f1b035ba370e7078dc39c3566b1cd36039b9c70798d6cd8e680d9e346e39a1ad3966b06b4d668d86acd639a6b0d66b435ad1c1cdc3c39a6b1cd360d9ac6cd86b35a0d9b1cd86cd8d986cd353600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrlrrrrrlllrllllllrrrllrl pass_llllrrrrrrllrlrrrrrlllrllllllrrrllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.l pass_llllrrrrrrllrlrrrrrlllrllllllrrrlll pass_llllrrrrrrllrlrrrrrlllrllllllrrrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1e6e87839e1c7c6399bc3a6b0e6e035e370dc1cdc3c39a6cd1cd8d80ddc61d35b363980399bb8c3a6b9b1ce03c6f206f30e9b9b1c0e6e83c67363639b06cd8e6c366c6cd0736363669a8d9a6a6ac1e71c3666ac35ac6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x79e86e0e71e1d8d4d6c6c8dd87636700f19cecc3b1ad83746e06eb0e9ad0f1b8359c726ccd1ad358d9a03a6b746e1cf01b9e1c3719cd8e6366c03b1b31ad8d91cec3b31b381acd36966cb06b34d9672c3686cce393671a35b1b31acd0d69acd60d69acd1b06e8e6d0e6e0d9b1b26b3474d8d9a0d71a6b3473636686b4d66c0e6c6cd1b361b34d8d66c1acd8d9b0d66b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7a3771839e0d7379839e073798370eb86e3873368da474d6d0ece1b33601b8e3c9ada7381b9c70e666ad06f30e9ad80e9ada6c1d98e66b06e8e6d06d398d8d9359c72366c6cc6cd3601f18e66ec3a6b60f1b80dcdc37073c3c3a6c6cd87363600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r.l.r.l pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrlrll pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrlrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7337c70798e67a37839bb007a3771e00f9874d737839e80737c6078cd9cd1e360d9cc7361ad36683d1bc1cf41ab3963b1c9ae341b3963c726b3435ad03cdd0dc1cf0f0d9ac6cf1c81b8e39e1d8d91bb0e9ad80dc763646ec39b41cb34d966ac00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrlrl pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r.l pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrll pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7a3e6f8c1b80fa0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.r pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrl pass_llllrrrrrrllrlrrrrrlllrllllllrrrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.l pass_llllrrrrrrllrlrrrrrlllrllllllrrrll pass_llllrrrrrrllrlrrrrrlllrllllllrrrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1af9874d734dc0737c700f474f33701cf981ccd6d0d6d1c39a6e1b46d23b386ce36a1ccd69cd835a7346c039bcc1bc1e71e0dc786b4d9a0f1c6cd8d9cc1b3639b0d6b40f31b39b1cd81ae6e1b839b1b86cd8e69b00771c371c6b4d9a0e66cd8e6c1b3639b0dad03a6b9b1b81b9c78371c6cd366c035a6cd1b1b26b5a38e473639b0d5ad0d6b470d9a6cd86d61b480
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7d0e3ce1ccda1b369cd0d9b1c1d3b360ee386e38d6b403cc6b61d9b0d6c707b383e3878cdb01b2ce58d9c71c9b68e340de71b81dc70f1c6b4d9b01f30e9ae6c6e01cd8dc35ad0dad18d69b361b46c8e66cd39b06cd39b0da1cd8dc35a6cd0d69b346c06e3c36b0dac635a7361b1b2399b4e6c1b4e70d8736370d66cd0d66b470359a6d2ce580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.r.l.l pass_llllrrrrrrllrlrrrrrlllrllllllrrrrlll pass_llllrrrrrrllrlrrrrrlllrllllllrrrrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f30e9f6707c6399ad39a07a379c6e0037be60f00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.r.l pass_llllrrrrrrllrlrrrrrlllrllllllrrrrll pass_llllrrrrrrllrlrrrrrlllrllllllrrrrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7fcc1e07c70e674d7363703b8f06e38d9a6cd80f98798d73639c007cc3a79bb8e0737400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.r pass_llllrrrrrrllrlrrrrrlllrllllllrrrrl pass_llllrrrrrrllrlrrrrrlllrllllllrrrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.r pass_llllrrrrrrllrlrrrrrlllrllllllrrrl pass_llllrrrrrrllrlrrrrrlllrllllllrrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrlllrllllllrrl pass_llllrrrrrrllrlrrrrrlllrllllllrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrllllllrl pass_llllrrrrrrllrlrrrrrlllrllllllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrlllllll pass_llllrrrrrrllrlrrrrrlllrllllllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b334d963b1b27338e4359ad0d66b470e59ac6d8cd36586d61b58c3a6b875b0dc61bb83cc733681b2ce58d71c726d2c1cb358dc71a6d2c36b0738da364d673471c8d6d3986d34e1acd8d9835a6cb3960d69cb3586c0e59ac6d6334d960e59ac6d6334d961b50
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f0e366b1ccd8366b1b361b5a0d9e391f0e9ac1ad3659cb06b4d66b0d835b8e9a8e6f01ce98e6f0359a6ce581cdd8370f1c9b2c76358db1b20f1a6cb1d353b1c86b36680dad19a6cb1acd3672c368da4d69acd1c720dac669b2c6b4d9cb0da364d66b471c86b35a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrlllllrllll pass_llllrrrrrrllrlrrrrrlllrlllllrlllr
