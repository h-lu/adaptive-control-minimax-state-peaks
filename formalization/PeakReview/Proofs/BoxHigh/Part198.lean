module

public import PeakReview.Proofs.BoxHigh.Part197

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7954 leaves, numbered 1533639 through 1541592 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6e39bc6f00de1d8dcdc39b00e6e39b81e39b839b1b1ce635a078e6c365b23669cd361b41b8dc7361b8e6c0e6e1ce706cd635a3669ac0f1b1b8e686b2d64734d6366c356a03e3c1cf0de1e361bb0e9ac073c371b4738da0dc7361b8e6c1b34d3669b01b7873703c78738e6c39c6b03c6e1cd8d6369b06e39a366c359b1b301bc39a3c6d86cd835a69ad34366731ac6ccd8d686ad90d65ac99b4c3a6c6cd1cd3586cd34d9a1b34d8d668d96a1acb64cd5980
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x73c3761d8e7370e6ec01bb83cf06cf1ce86e39b0039cf8f01e39bc6f006f1be307376039e1f079b8783719d358d9a399b035ccd8e6c1b8d8e70d65b20ec6d9b1cd06e69a399ac03e1b7074dae4366cc3b873586ce35981be383b1b360e761d8d9a0e671b1b2d4c6cd1acd36636680e73760f1ce81b70e6e0ec73586cd8d9876366359b01cdd839b83b1b346ccd8736366839b46cd61d3636686b36358d66c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.l pass_llllrrrrrrllrrrlrllrllrrrllllrlll pass_llllrrrrrrllrrrlrllrllrrrllllrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e8e79c780e6ec0f19cd36371b41b8e68f46e0d5ad341cd8e70da8d96c987c6c73839e1e1cd3639b1b03c71ab646cd39a380de8dc39e073743c3b472e31b3347635b439b01e339a6c6cd839c6d1e361aad641f18d9bac39ac3c6e039e3639b0738e6e0da69b4d01b2d3539b31ad0e3acd13a94e6b1b46e39a1acb5a47334d8d66c6b0ea1ab64ce40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e33a79b1cde01e6c6e0dc71ab99b01bb8e0e9b71b1cd8037c70798d6f0e68f1b807a3771c06f0f0d5e364d5c83c66d1bb60ec7321e950e66d1b8e61d51aad5a6a2399d3ae439b30dd874e06f8c3a6d6839bb0367871d926b1ad58d66366681cdc370d69a734d839b31ad1ce3686ad6403d1bac1cf072d5b23669cd1c36668f2c6e335a86b3981f1b1b839c71b4d39a68399b51b2e4c3c9ad9b1cd81d636670356c9726a6cb66335a98d680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6f43c3c789e2c79c35e6835e686b9c20ec7a1e8d7846f38dc0ee3c1e38d5b3406ad736175275283a7a1e8de11be383cc6b57206ad6e17527286bc2ea4ea5399ab6686cd39b0e873398e36c90e0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r.r.l.l pass_llllrrrrrrllrrrlrllrllrrrllllrlrrlll pass_llllrrrrrrllrrrlrllrllrrrllllrlrrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6f8e0f8c6b79c1e635b9a07a39e71e003d1cf3d0f00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r.r.l pass_llllrrrrrrllrrrlrllrllrrrllllrlrrll pass_llllrrrrrrllrrrlrllrllrrrllllrlrrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x78ce9e6f073798079bc1bd0371e1e393963cc7c878d6406ef43c0f8c6b7661d361e37800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r.r pass_llllrrrrrrllrrrlrllrllrrrllllrlrrl pass_llllrrrrrrllrrrlrllrllrrrllllrlrrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.r pass_llllrrrrrrllrrrlrllrllrrrllllrlrl pass_llllrrrrrrllrrrlrllrllrrrllllrlrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllrllrrrllllrll pass_llllrrrrrrllrrrlrllrllrrrllllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6ec3c6e6e8737803761dc367377039cf8f000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r pass_llllrrrrrrllrrrlrllrllrrrllllrl pass_llllrrrrrrllrrrlrllrllrrrllllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l pass_llllrrrrrrllrrrlrllrllrrrlllll pass_llllrrrrrrllrrrlrllrllrrrllllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1e635b8e68e6c0f363706e38d9a6a0ddc61d8d9b039a6d1b361ab586b4d9a31b34d4d8d91cd335635668d99b03c6c7386b34d9a1b363668d86cd364d58d5987335635668d666b072b4d59ac0d9b2c6ccd361acd3586cd358d9a1acd35a3669b06ccd3668d9a6c356b40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ae731cd839b1bc1ad366839ec1b86cd963c6c9ab9078d36399e36436a0f3783781e3c369ab1d339a078ce9c7346e39a0dd1cd878d86ad359b00d6b459b2c6ce539c9ab0e36935a6b345c835a6cd871c9ab568b46cda3673436b4356ad13566b1cd361c6d486d43a78758d646ec3a6c1ab4d59ac1b2ce5359a6b0e1acd4d9a39a6b0d5ad0d69b34478d8dc3669b1b3439a6b1b361ab50d9b1b346ac6acd072b4da966b06d2ce535a6a6726cb0e0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrllrrrlllrlllllll pass_llllrrrrrrllrrrlrllrllrrrlllrllllllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7c78366f38f03cc6b66c7303d1ceb00d9e8e760dc78da073760e6e83cd346ccd86cd3586d366359b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x79be3c073d037a1e1dc783c71b34d9b0399b3c7237876341e3a639bc0d69ab3503cc6b6731cd81f46e1ce0e78786d358e69b003c67c635bb0e9ae0f1b80de370e781cf0f0e9a9b34734d80de78707935b3639a01bcf43c0f8c6b71cd878d80f46f38e039bb073c1b2d3658e6a6cd078e4d968e9a9cd0dac1d358e68dc6c3569acd8359a9acd87078ce69b1b360d9b1cd86cd36439b1b1b2d1b3353600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrllrrrlllrlllllrl pass_llllrrrrrrllrrrlrllrllrrrlllrlllllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.l pass_llllrrrrrrllrrrlrllrllrrrlllrllllll pass_llllrrrrrrllrrrlrllrllrrrlllrlllllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6f46ee307376039e87879b86e0dc71cd358d9b039733636686cd8e6c3669a83b1b669a1b58d9a03c6f07636cd390dccd1ccd83b1b61cd3581bb8e0f31b35839d8763660e6c71ab1ab346ccd61b34d636680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e8dde1c0e78399bad83b3878cd83761d3a06f30e9d6839ba0e71726d2c6b6364d6681cdd8370d6c6b31b33473636683ac6cd1acd61d38e686b34d66c079b8783719cd8d9a399b035ccd8d9b06cd8e6c3669a80f37983781bc3c3b87326b636474da39ac0733a6d874d61b8e60dd874d878dc1b334d63669b01e4d6e398e6c0f363c1b8cd9b1b206e3693666723ac6cc6b3436b4359acd13566b1b34d86c6d48e71cd1b361acd36686b363668d86cd364d58d5980
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ccde786e077a1e0f1c74cf1b2378758e6406f8e0f26b761d3a1cdc00f98763cde0e6ec01cdde1c078f0d9b1ccda0d9b1b3c6a1b50de1dc351ec3a7606b4d9672872cd4da6cb0e0e66cf1b23761d381e3639ba0d5a6acd607374370d6726ac734d60ec6c9acd1cd8e686b5a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.r.l.r pass_llllrrrrrrllrrrlrllrllrrrlllrllllrlrl pass_llllrrrrrrllrrrlrllrllrrrlllrllllrlrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllrllrrrlllrllllrll pass_llllrrrrrrllrrrlrllrllrrrlllrllllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e8de7a1e039cf8f00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.r pass_llllrrrrrrllrrrlrllrllrrrlllrllllrl pass_llllrrrrrrllrrrlrllrllrrrlllrllllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.l pass_llllrrrrrrllrrrlrllrllrrrlllrlllll pass_llllrrrrrrllrrrlrllrllrrrlllrllllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ccddc781f1c399ad36681bcc3cc79b1cd803d1cf363701cdf1e01ce36a35b44e69cd871b235ad39b0734e70e1cd8dc35ad0d66cd1039bb8f01cf41ad9b1ce60e6c7361b5a0e6e1bc1ad366b06cd6399b0e0f363706f0e3669b36072d9b1b34366c7346ad01e71b83c71ad36683c66cd8d9b41b39a3c6c35ad03e31ad9b1cd81e6c6c39c71b34d40d5ad169b52c6cd8d9b0d8da9359a99c80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e3c3cc6b875b4366c474eb60f34dc1e3c3680ddc1d9e0e6706f383cc6b5b406d2ce536719c9b58b037c707c70d6cd39b01ec3a79b1ce01b8dc3636a4d69b3619c8f1c6b4d9a1ad39b0e1b3639b0da8d5ad1073356b4369cd139b1cd86d1b588f34e6c1ce370da86e3c35a6cd0d9a6cd87035a72cd40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.r.l.l pass_llllrrrrrrllrrrlrllrllrrrlllrlllrlll pass_llllrrrrrrllrrrlrllrllrrrlllrlllrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f30ec7c6f38dc0737c70039bbd0f00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.r.l pass_llllrrrrrrllrrrlrllrllrrrlllrlllrll pass_llllrrrrrrllrrrlrllrllrrrlllrlllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x73379f306e077a1e0f1c74f34e6c0f363706e3c356b40ddc781dc78399b36366d001be383e31adf1c1e635e3a639b807a3771800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.r pass_llllrrrrrrllrrrlrllrllrrrlllrlllrl pass_llllrrrrrrllrrrlrllrllrrrlllrlllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.l pass_llllrrrrrrllrrrlrllrllrrrlllrllll pass_llllrrrrrrllrrrlrllrllrrrlllrlllr
