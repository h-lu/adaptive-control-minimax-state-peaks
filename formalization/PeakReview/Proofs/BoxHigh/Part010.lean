module

public import PeakReview.Proofs.BoxHigh.Part009

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7592 leaves, numbered 77592 through 85183 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x74d6d0ece1b38e0de70798e66d80da59cb1b38e3936c58369672c738e3936c6686d60f1c6d46d26d398e391b69a3666c35b1b306b4e59a86b4d966a383746eb073706b5a35a6359b1b23ac6cd1acd81ad68d698d9b1b23a6b46cd83569ab3581d35a366c39b1ac359a6b1acd8359a6b1acd86b580da9672c6ad3566a38d935ac5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x79c399b0d9ada1b36383a6b673079c6e0dc786d40d966b1b368ce4da960da59cb1b4d8e3936a586d4399b86d1b526b3668e391ccd69cc35a7270e59b1b21ad396686b4e59a383771874d6b341b8e6d06e38da8da9359a71c8d9ac6b31acd078cdac36935a71c8dac6b346b360d69acd41b58d9a359b0d9b1b343566b1b34d83569ac6b361b580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1de8783c78798d9b435b361b3638376707c70f19b500f19bb3c0f8c78cd69b340dd1cf2c06f8e0f31ad69cd03d1bb0371e1b51b526b4e68e391ad69c8da7270d66c6cc03cf06e3798736b06e39d01ce39ba1b8e6c0e6e1cdc1d8d68d9b0e6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrlrrrrlllrrrlrl pass_llllrrrrrrllrlrlrlrrrrlllrrrlrr

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrlrlrlrrrrlllrrrll pass_llllrrrrrrllrlrlrlrrrrlllrrrlr

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1f61d35c1e8dd80f61d3c1bd81b2ce58f1c9b2c0df3078768d9399c723cc6ce1ada369076364e671c8e9ae1db0dc435a72cd03bd0f07c3c3b1b31ae36473b0eb86e301e38ddb07670e71c1bcc3a6b5a0375c1e6399b07a39d606b8cd3658e66c6c9accd00d966b1ae3936586d46d49ad39668e391d8dc4e671c8e9ad875b0d71835a72cd0d69b2cd470db1672c7336364d699a1b51ad620
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e8f9bb81bd00df8f00e66f0ee1b8c3761d35b01bb0ec6cc3d1bb03659a9b339369607a375c0e6f3035c6c9ad8cd1d6c35c639c6c6d20d6c6c9ae3391e70e670d9b46d21ad396681b9bb381cdd039bcc1bc1da364e71c723cc73386b68db10371e1e6399b435b3986d363839d9b07718f19b501d35b43b361b38e0dd9c1e4d6b40da59cb1b38e39369600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r pass_llllrrrrrrllrlrlrlrrrrlllrrrrl pass_llllrrrrrrllrlrlrlrrrrlllrrrrr

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrlrrrrlllrrrl pass_llllrrrrrrllrlrlrlrrrrlllrrrr

theorem pass_llllrrrrrrllrlrlrlrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrlrrrrlllrrl pass_llllrrrrrrllrlrlrlrrrrlllrrr

theorem pass_llllrrrrrrllrlrlrlrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrlrrrrlllrl pass_llllrrrrrrllrlrlrlrrrrlllrr

theorem pass_llllrrrrrrllrlrlrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrlrrrrllll pass_llllrrrrrrllrlrlrlrrrrlllr

theorem pass_llllrrrrrrllrlrlrlrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad39668e3936a58d5ad169b2c72cd35a72c36369356b46686d46b589ad3659a8e390
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x78e4d58dc78d90d5ab4359acd1c39669acd3961b1b48dd874d61bc3c6d06cb3536669ab06cb358dc726ac36a1b6364d668d9b1b34359acd0d66b3470359a6d2cd60
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e7b06e0fa1e1e393563a6a78e40f1e1d3c3b1b23761d8d701bc3b1b23761d3c0e59a6cb3960378de078f0dd87635873b0ec6cd8078f0dd878da1cec3a6b0371cda1bc39b06e364d5a3666c6cd00f1c9b2c76364dc721ab5a1ab5a31cb34d9672c363647370db1b239b61b6366c0e59a6cb4e583659a9b334d961b0d9c726ac6ccd8d9a1ab5a1ab568c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.r.l.l pass_llllrrrrrrllrlrlrlrrrrllrlrlll pass_llllrrrrrrllrlrlrlrrrrllrlrllr

theorem pass_llllrrrrrrllrlrlrlrrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f239f874c73e00f1cdbc37803c678e4d58d9e390734d8f1e350d5ab41f0e9a8e6f039669ab3960e59a6d3961b06cf874c737603d1b8737606acd4e69b2c0e6e8737078e4d963b1b31ce3641d8d9359a39b1b6364356ad00d739a3c74d41b98f870d66b341e3c37a0d669cd3658366a734d586d41b9f06f40df0786ce58f1c9ac0f1e1d8d4e68e6e1b63641d339c8de1d8d435a72cd01acd668ce4da58d59ac78e4d586d46d49acd668ce40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrlrlrlrrrrllrlrll pass_llllrrrrrrllrlrlrlrrrrllrlrlr

theorem pass_llllrrrrrrllrlrlrlrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ec3ce1b366d80f9f01f8635cd8e78e4039c6d61ad8c6d3668e391b8fc0d9a6cd60e69b3961b0e69ab1d3539a1ad61ab5a3039b86cc738d8d91b8d9cd839b1b4371bc61ab5a1ad68c1acd3659ac0e66d8e66d06e3730d6b073c68f874c35a72cd0d69acd4707c763647a3703c74d1e8f81acd35672c0dec1f41acd3658ec6c9acd0734d963b1a9e390d5ad01b52d3963569b2cd61c6c9ad68b41ad68cd3658d9a6ce586c6c9ab5a33435ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrlrrrrllrlrl pass_llllrrrrrrllrlrlrlrrrrllrlrr

theorem pass_llllrrrrrrllrlrlrlrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrlrrrrllrll pass_llllrrrrrrllrlrlrlrrrrllrlr

theorem pass_llllrrrrrrllrlrlrlrrrrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ad3963b1b26ccd0da8d6b135a6cb351c723b1b31b363691b70d9b4366b1acc1ab4d966a1cb34da59ac386b4cd35636669b3436a35ad10d672cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x738dd8763586e8e7680dd874f0737701b2ce58d71c9b2c0e6f381cdd81b68da4d9c6723b3873386cda369076371399c723cc6b86db0d6c435a72cd03c786e39b9c0de1e378d01b3760dc736c0db86e2738e3646e6e0e786c3c66b1acc06ce760dc736c0dce1b8da86cd635986d8d9b0d9a6b03b1cd686cd636686d8d9b0d9a6b06b4b358d99a6b403659a9b33936961b1b526ad5a3346da36939c672366d39a1b39a386ce4d8d90d5ab435a72cd18da966b1b334d61b1b520
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l pass_llllrrrrrrllrlrlrlrrrrllrrllll pass_llllrrrrrrllrlrlrlrrrrllrrlllr

theorem pass_llllrrrrrrllrlrlrlrrrrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x73d83c3672c78d4da0e69ab1d3539c86d60dc78d91bb0e9ac1ad396686ad3659ac383c786e3b1b23761d8d81bc3b1a8dd1cdc0e59a6cb39606e3760dc736e0359a6cb1b6364dc6683c726cb1b6364d9c721ad6036a59cb1ab4d966a38e4da960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1cf37839e80ee3c1e38e9a9e391bc3b1b2039f1b81f1b83c786ec39b837878db6003d1b873d81cb34da6cb06acd63c726ac36876364d668e9c76364356ad0d672cd186e39b83b1b26b3474d8db1b20e9a78e473c3b1b21ace59a0dd8798d7073b0ec6cda06cb3539c6726d4b06cb3963671c9ad8b0da80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.r pass_llllrrrrrrllrlrlrlrrrrllrrllrl pass_llllrrrrrrllrlrlrlrrrrllrrllrr

theorem pass_llllrrrrrrllrlrlrlrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrlrlrlrrrrllrrlll pass_llllrrrrrrllrlrlrlrrrrllrrllr

theorem pass_llllrrrrrrllrlrlrlrrrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1f0e9a8e6f039669ab3960e59a734d961b0f1c9b2c76358f1b21ab5a1ab568c37a1e1e364d5a3a71d8d9076364e7237876364359acd06ec3b1b30f61ced03659a9b334d960d966b1ae3936586d40d966a6ad68cd365836a59cb1ad39668e3936a586d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1dc7c0e71b34da6c0e6734d8d9e39073368f1d350d5ad03cc6b67347c3a607e1b1cdd80f46e1bd06acd4e726cb00d9a6cd61c6c9ad68b4734d8dc78d4356b4356ad18e59a6d3961b1b48369cd86d1b526b359a3391cf1c8f1b0d69cb3435a6acd470d9cb1e393561b51b521ace59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.r pass_llllrrrrrrllrlrlrlrrrrllrrlrl pass_llllrrrrrrllrlrlrlrrrrllrrlrr

theorem pass_llllrrrrrrllrlrlrlrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrlrlrlrrrrllrrll pass_llllrrrrrrllrlrlrlrrrrllrrlr
