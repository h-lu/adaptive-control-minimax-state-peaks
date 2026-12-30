module

public import PeakReview.Proofs.BoxHigh.Part214

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7924 leaves, numbered 1665025 through 1672948 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x76f307379e00f1e1e63ad39a0dcd8e7306e370dad03b86e6c73981bc78c78e6c0de873706cd4da6b003c7c1dc378e98f1e380de3c743d1cd81bd839b83c6c9ab4734d680f8f073d1cd86e39a06cdc7346cd839b1cd86b4d8d9a01bcf03e3c1cdd874d86e39a037c781f1e0dc6e36366c037c1bd06b4da6ac1b363c66d0e1d8cd9a8e6c6cd0d5ab43569acd847370e6c39a6b1acd839b1b34734d61ab50e69ac6cd86ccd46cd353600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrrrlllllrllllrrll pass_llllrrrrrrllrrrlrllrrrlllllrllllrrlr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cdd839bcf00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrrlllllrllllrrl pass_llllrrrrrrllrrrlrllrrrlllllrllllrrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrrlllllrllllrl pass_llllrrrrrrllrrrlrllrrrlllllrllllrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l pass_llllrrrrrrllrrrlrllrrrlllllrlllll pass_llllrrrrrrllrrrlrllrrrlllllrllllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cab56ce585c9d4a78d93568ec69b3436a356ad13566a6b3619d217527a9528
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cef43e03e3706f0e71b1ce3680e76e1cd81e6c7360f1e1cd358d9b00f1cc73706ab5a686e4d4e6b1ad0c6d2da68cea478e70f1cd0d9a6b1acd839a6b1b361b2d4369a6cd1c6cb53039c763c39b239c73606ec3b1b43d1ce0d966a6ad3581e398dc73435a69acd0e6c6b1b34d875078f0e71b4734d8371cd1b361acd8d9a0d9b1b361b34d46b34d93581d668ab59a6c9c6c9cb40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x78f83bc3e81e38d9b1e33720733c66d1bc3c6c83e1dc31e8e7606ab659a81f1e0d9b3b1b23747360371ba39ac371cd0739c3c73836669ac6cd3600de6c73e01e6ec1bd03c71ce4d58ec673501cef43e03f0de073c39c734738d806cda39d8c36a356b44d9ca739365866d48f46e1ce7072b4d59ac1b3658e6a6b43874d4d9a39a6b0d6b43569b3440
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrrrlllllrlllrllrll pass_llllrrrrrrllrrrlrllrrrlllllrlllrllrlr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x73e7037a0dd89d8a79a7360f1e1d43c78751ab66e420f3c1aea1e8d73611e63cd8e6c0f3639b06e3c356ce501b56cd85c9d5283cc7a1e8d6e11d3cd8e6c0f3639c1e38d5b4d01b56cda17549d4a1adc2ea4ea5371e1ab727286cd37878d90c6cd371cd0cead35108
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrrlllllrlllrllrl pass_llllrrrrrrllrrrlrllrrrlllllrlllrllrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrrlllllrlllrlll pass_llllrrrrrrllrrrlrllrrrlllllrlllrllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6f8f03e3c1ad66cda037c781e78367c39a37473600e69cd85d49d4a6f836f03578d935a0f1a6e47638d9a8754399b1cd8d68751aad69a20d9b3366e41cd8e6e0f2a1cd8e6e0f2a357a371356846de1d8d61bb0e9b039bb073741b2ce5366a6b40e6e1cdc1b39358d9a6b076363668e6c6cd0d5acd01d56cb35172752836ae6873639c3a872ccd5a91ce6c6cd839b1e3986cb590e69cd19ab64c1d969a86ae69b0baa4d4e69ac734d61b51acb649ad08
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ccdc8ddb07b0e710ea8e55ce2ecd13cc51355ccbb13a5168
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrrrlllllrlllrlrll pass_llllrrrrrrllrrrlrllrrrlllllrlllrlrlr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x798fb0ec63d1bcd39c00fa398e6ecf006f983c3789e29e66e0f1c750f19d46ae6c203b1b9bbe0f01cdf1f001b9bce078e7c6e00f86f81f1e0d9ccda371b40e6cb66873639b0d5a83e3e073c371cd1ce36073c3669b343c6d1b361ab6400
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r pass_llllrrrrrrllrrrlrllrrrlllllrlllrlrl pass_llllrrrrrrllrrrlrllrrrlllllrlllrlrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrrlllllrlllrll pass_llllrrrrrrllrrrlrllrrrlllllrlllrlr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1f1c3b3b1a8f61e63c03ee0ee18f9874ed39b007379e037cc0d5c9da29db4366c4dc7871b5203a7d1d3ada073766e0079bcd8dc0737c7803e87879a7383c7870f1c6ad686b4d9b0c3b8f07335a6cd073366c6cdc839b1cd86d400f1a9b91d8cec6e21d46ae5689cab9e17275a28b91bb43b4d8738e0dd9e07c78399b5a0395a6b68b365837166d2c7338da4da7345c870f1c6d61ace689cd8e6c38da91ad9a6cd839b1cd870e6c73781ab5686b4da6ac21b5686ad36b459ca20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6f9837c0f363c6f406f83e83578d9371681be0f0d5e8dc4dc5c83c66e473b9a0ee61cf08795079bb3c073f1e00f1e1db0e71399c6da23cf06b686d69b3439a736180f1e1e78399b5a0d7668734e6c23e38766c73606e731ec3b1c0e6f06f606ab66cb006ee3703b8f07335a6cd80df1e07c70db3723676300da736172758a73639c36a356cd1366ac78cdc871b5200
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrrlllllrlllrrl pass_llllrrrrrrllrrrlrllrrrlllllrlllrrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r pass_llllrrrrrrllrrrlrllrrrlllllrlllrl pass_llllrrrrrrllrrrlrllrrrlllllrlllrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l pass_llllrrrrrrllrrrlrllrrrlllllrllll pass_llllrrrrrrllrrrlrllrrrlllllrlllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1be3c0f8f06cdf1c1e70dbe3c0f8e1ad5cd03e61d3e398e6e001bb83cf073c78f370e6e01bb0ec6e6c73600037c781f1f039e1be3c0f8f06cddc1e7839cd3506f30ec6cd8039f1f01f86f039e1cec3a6b0e71cd000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrrlllllrlll pass_llllrrrrrrllrrrlrllrrrlllllrllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7379e039be3c03737c780e73e3c01f0f83e3c1cf61cd86e39a06cdc6d1b8d839b873986b4d359a07c78366cd8d9b0371b36366873639a365a01f0dec0f3c1ce5b21cce5c987c6d83c786cb50e71b1b2d4c0e7c6e079cc39e1b2d9078f3639a0dcd3478cd581cd8e6c356a365b26399a39b1b31ab1ab31b33406f1ced8e41f0ec76037c1cdd81f1b439e1b34d43c71ab1b2cd0eb1ccd1b33580e6ec1cdd0799a399b0d9a6b0da6b1acd07636b0db1b30ec6c6cd835666b1b346cd3600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x73d878dcdd83c73b9006ee0f3c1be1d8dac1bb0ec6c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l.l.l pass_llllrrrrrrllrrrlrllrrrlllllrlrllll pass_llllrrrrrrllrrrlrllrrrlllllrlrlllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e78378f1e6f3c0737c7800f61d8dce7c780f1cecd000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l.l pass_llllrrrrrrllrrrlrllrrrlllllrlrlll pass_llllrrrrrrllrrrlrllrrrlllllrlrllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1d8de8e9e6c737a00f1cf379e036f3000dcde6c73e00f1cef0de007d0e6f03cd8e6f01f0f0d5e364d9681e3c3578d4d5a0d9b46f83c7287541df381cf80f1e1e78376683e68734e708f31bc6c7a39c06e6c78d83c73c1ab69a00de1e4f90e6c8f1b9721cd981f8c3a75a0dde0770e6b5039a717526a78dc36365b26366800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrrrlllllrlrll pass_llllrrrrrrllrrrlrllrrrlllllrlrlr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1e3e0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.r pass_llllrrrrrrllrrrlrllrrrlllllrlrl pass_llllrrrrrrllrrrlrllrrrlllllrlrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrrlllllrll pass_llllrrrrrrllrrrlrllrrrlllllrlr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6f1cefc7036ec01e3c79bcf01cdf1e000df07376079bb06f9c03c786e4d58ec678da40f1e1dc358ed1ada23cc76c1b69cd8371e1c06ee0f3c1ae0de7079c36ada0395a6cd8b4da9603b760e6f3c01e3c3b1e1b5b436711dc36b683734d9b06d8e6c368078f83b86e69cd81b9b1ce6836c73706ad681f1e0e739a366c0d9b36366c1cd8e6c359a6c80de781f1e0e6cd8d9b406f8f03e3c1b8d9b1b34078db0e36b44d69b4d617239b1cd86b36686cd4d9b0c6cd8d9a36356400
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1d8de379b1cdc03c73bd839bb000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.l pass_llllrrrrrrllrrrlrllrrrlllllrrllll pass_llllrrrrrrllrrrlrllrrrlllllrrlllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x798fcf03e3875ad03e61d8f34e6c00df383cc79b1ce980f46f37839bb80073f1c0df303b34e6c1cd8e70e1cd8df0356b43669b3611e731cd8371e1ad367283e8786d3658f1b2732e41ccdc8dc768dc436a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrrrlllllrrlll pass_llllrrrrrrllrrrlrllrrrlllllrrllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x78f0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrrrlllllrrll pass_llllrrrrrrllrrrlrllrrrlllllrrlr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1fb06f700
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrrlllllrrl pass_llllrrrrrrllrrrlrllrrrlllllrrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrrlllllrl pass_llllrrrrrrllrrrlrllrrrlllllrr

theorem pass_llllrrrrrrllrrrlrllrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrrllllll pass_llllrrrrrrllrrrlrllrrrlllllr

theorem pass_llllrrrrrrllrrrlrllrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1f60fcf00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l pass_llllrrrrrrllrrrlrllrrrlllll pass_llllrrrrrrllrrrlrllrrrllllr

theorem pass_llllrrrrrrllrrrlrllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1def839bcf001e39e6f8f80737e1f8000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l pass_llllrrrrrrllrrrlrllrrrllll pass_llllrrrrrrllrrrlrllrrrlllr

theorem pass_llllrrrrrrllrrrlrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ffe381f600def7039be3c000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l pass_llllrrrrrrllrrrlrllrrrlll pass_llllrrrrrrllrrrlrllrrrllr
