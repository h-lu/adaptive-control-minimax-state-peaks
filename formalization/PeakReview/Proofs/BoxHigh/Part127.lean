module

public import PeakReview.Proofs.BoxHigh.Part126

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7689 leaves, numbered 984158 through 991846 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ec3b1b9ce1e360377079e0dcd8e680f1e1b3539a6b06cda3673436a1b8e68e66c35a6cd0d669acd1878f0da6c6cd0e66c6cd86ad0d9b1b31ab1ab340f3639cc1e3e0d69b4d607c3c39a6b1b360e66d1b361ab506f1b1cd83c6d86cd8d90db1cd86ccd46cd353606ad5a2cda58d9a6a66c9ab40de398e6c1e370d9b1b341b8e6c3669a8d9b1b26ac1b9a6c8e6c7346ac39a69a6b306b34d9363564d99a3666c6b41ccd8d9a3658d9a6a68d59a6b0d9669ac6cd0d5a6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrllll pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x73cddc0e6f8f003cdf1e039bcc078f83cf06e6c6cd81cd9b1b3439b1cd1b2d07c70d9b34d4366ac72cd00ec79bcc1e39d01b9cec1e39c0f87d0763668d99ac39ac6cd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrlll pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7e0dec0fe0dee01cf0e79b1cdc079b873983c7c1cd35a39a6c0763ce639b0373639b078dc3669a8078f0ec79cc73606f1b1cd83c6e1b363641e78373639a0dcd351cd8e4d580ddc1e78373639b01be3c0f8e1cd9607c3c39a6b1b34399b1b361b34d4366c6cd1ab1b2d4d0dc7346cb1b34d4d1ab34d601e6f8e0737603c7879e0dcd8e4372d4734d360f31cd86cd3580f1f0798e6ac3669b30ec6cc6b3606f30ec6cd0e747358359a6b1b346b34d600
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrll pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1f0fc0fc3e06cde1db0e78473ada0f34e6c1e3c36a01b8e76736076c7360f1e1ab5a078f3639b03cdc3c6c1e3c369ac6cd803c78f3639b01ec3b1bc731cd8078f0e36b44d9a6cd85c8f1f06b4d9a86cd366c31b368e66c36a359b34407ec1b7700e7878f3639b03cd8f1b07c3c35a6cd03b1b9b1cd81b9b1cd0f1cd1b2c03c78763e3639b0373639a1e36c3669a83cf06e69a86d58e669a06ee0f3c1b9b1b340df1c1e6366ac0f1e1b363646cd8d9a361b34d4d8d5986d8e4d58d59a3666c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x79bf0fc01e39dee0737c7000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrrl pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrl pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrlrrrl pass_llllrrrrrrllrrllrlrrrrrlllrlrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrlllrlrrl pass_llllrrrrrrllrrllrlrrrrrlllrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrlrl pass_llllrrrrrrllrrllrlrrrrrlllrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrlllrll pass_llllrrrrrrllrrllrlrrrrrlllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ab64b93536669ad0ba93a94d9a6c6b346ac6cd3526acb42f2a4
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b52ce5395a6acd45c9b52c2
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e568
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6f1ce1e3983e1cdc1b4d6369b039b87361cd36359a1cd358d9b0d9a6a0e6cd8d9b073639b0d9a6a1cd8e68d963669a9a0d59a9acd86726acb1b34d4d364d668399cd1cd3586d61ab4d9a26b34d938d91b36364d58d59a3666c1ad5a0da6c6cd1ab1b2d346accd61ab34d636686acd4d66c1b2d358d69b0e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x79a7360dc7870f1e1ab5a1b34d9b08f3639cc1e3e0d69b3507c3e0dc9b2c734d68399cd1ce39a1b503569b5a2ce50dad16729b34d9b0e369359acd16870e66e4733a6a1b51ab95a26cb35359a6b0e36a4738e68e6c6b0d5a6cd0d66b1acd870d66c6cd1ac6ac875a1ad36a59a88
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrrllrlrrrl pass_llllrrrrrrllrrllrlrrrrrlllrrllrlrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrlllrrllrlrrl pass_llllrrrrrrllrrllrlrrrrrlllrrllrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrrllrlrl pass_llllrrrrrrllrrllrlrrrrrlllrrllrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrlllrrllrll pass_llllrrrrrrllrrllrlrrrrrlllrrllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7952ae66726b9a2d1db4369cd139b1b871b588746ae5689aad69b3617279528b42ea4d4
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrlllrrllrl pass_llllrrrrrrllrrllrlrrrrrlllrrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrlllrrlll pass_llllrrrrrrllrrllrlrrrrrlllrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7ca956b4d668b4ea53669a99b26ad0ba93ac9454
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6e6c78e60de1cdc1cd358e69ac0f1cd86ad91b34da68c39b8e68d9b073639b0d69b1b341cd8e6c365a8d9a6c9b03596b25d49a9acb64cd598d6839c73473636686ab591acd358d66c3a86cb64ce4734d63668d968d9a6a6c35666b075a436a669ac6ad4cd8d61d46b2d692371b34d91cd8e68d58734d3635661ccd8d66359b06b3358d68d9a6c1b2cd358d668d669ac359a6cd06b36358d66c356a3596c983aad92d350
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x72e4ce4d4d96c99ad4c6b42eb4d1394d96c99ab31ad1accd635a1ab591ad34d668c6ad4cd0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x73c39f1cd81da39c61dc3736371b0372e46ce68e0377078dcd39a06f8f03e3c1b3669b3601e3c365b2366c73361c35a99a371cd86cb591cd358da6c356a1b2d9336603e1cd86ec3c7306ccd358da669ac1b68dc98d9a366ad472e631b3343596b20f87c1f1e0d9b363668366cb51cd8e6360f31b8d58733635981be3c0f8d873c365a839e68758d9a0e6c7346cb46cd35361ab335872cd358d6681cecd0ec6cc3c761b4d60d699b1ac6b363583c71ab1acc6ccd1b3358d9a1ad2d640
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrlllrrlrrllrl pass_llllrrrrrrllrrllrlrrrrrlllrrlrrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlll pass_llllrrrrrrllrrllrlrrrrrlllrrlrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4d9b0b936ad16366d1b3b1c86d46ad5a26b394d99a9ad0e36a4336b44d6b3668b9394537474d61ce39a1ab4d66c1b2d358d9a6c386cd358d66c35a35a6a47336366c3669a8d669a9b0d9669ac1acd59a86d4b394d5969ac31ab33535a359a6b0ea356cd10
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1be3c0f8f06cd9b1b340df1e07c639c6ac0db87361b4d8d9a1ccd6366c3666a1b363668d58d966873639a356365a68d599ac0e6e36366c1cd8e6c359b1b21cd8e6c3669a8d9a6a6c1b8d9a6a39a726b0e5a69b306cd35363566359a3666c6b40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78f0ec6e73878e701bc73878e60f86d8736358d9b01e78378d8d9b039b36366873639b0d9a6a0377079e0de398d9b01be3c0f8f06cd9b1b3407c3e0e6a6b4734d60e71cd1ce3686ad66839c734733586b363646b363668d836c7361b36366873363668d586cd364d8d5980
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlrll pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ec3b1b9b878e700ddc1e78378e6c371b403c786e4e53b1c9b33641b3c6c8dd8763660ead06f0e68e747360eb34365a6a6ccd35a11f0f83b1b31acd1cd8d6839d1cd61ce39a1ab35359b039c734733586b34d9a1b34d8d668d580f37839cec078f8366cb1e364d9681f0de0ec7326cb474d6359a0e7874d98738e6c1aad6681bc73878e683e1cdc1cd4d9a39a6b039b87361cd358d66c1cd8d68e69b0d669a81cad3659a8b93a94d669ad1ad361b46ad626cd3533640
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cf0e9e6c736079b1cde03c786b4d9ab01e3cd8e6f00f3760e7381e3e0f1c9b2d1d364d66803d8763cd8e6c07b0ec6e73878e70078f0da8d66cd1366c6cdc871b523c786b4dc9b2c1b36367364386cec6c8e747360d5ab4395a6ad35840
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlrrl pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlrl pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrll pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrlr
