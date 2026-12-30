module

public import PeakReview.Proofs.BoxHigh.Part101

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7831 leaves, numbered 790299 through 798129 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrlllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7ce0ee3763701cde0e69b39603dc6ec6e01f61dc366d81e8e9da73600dcec1be701b8e4dc668ed86e31b370d8d900f1b986d686b5a31b34e59cb0d8d91e3b1c8f61e70dc70359a6cb3960d9a72ce586d0dc71c9b62c7336b0db46369cd86c6c86b35686b4d668e0366b686e386cdb0da3691cf839a6cd960d9b61b50e6733476398d9b1b21ad359a1ad359a381acd369672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrlllllrlrll pass_llllrrrrrrllrlrrrrrlllllrlrlr

theorem pass_llllrrrrrrllrlrrrrrlllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1e3b1ce0f61e70d9b6039672c6e38e4dac6683672c738e4dc6686b5a0d9b61b8c6d39b0e3647378369b358366d86c399cb1d8e4dc71c86ad686b35a381ab659ca1acd3659cb0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrlllllrlrl pass_llllrrrrrrllrlrrrrrlllllrlrr

theorem pass_llllrrrrrrllrlrrrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllllrll pass_llllrrrrrrllrlrrrrrlllllrlr

theorem pass_llllrrrrrrllrlrrrrrlllllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b5a334e9639669b5a2d36586d1b526b4e59a38e43a8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d4b2d5a6d2ce5871b26ad68b90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1e38e99e391bc3b1a83678e47c3a706b4e59ac0dd874ec1cde701b2cd963b1b26ce38e41acd3658ec6c9cce390d6b40d7a3760e7cc073760de839a6cb1d8d935c72073d0f0f3873386b6c36c474ed83b3c1b38d80f31ae1d6c35b186eb83ce1ccda072cd4d6c669b2c035a72cd1c726b5a2d1ab3658ec6c9cce390dad0d6b4639669b62cd961b1b4835a6acd61b1b26ad68ce478e4d963a6a78d90d5ad0d66b470e59ac6e33936961b51b521ad359a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1d35cd8e703cf0dc1b8f0d9ac6cd80ddc70798e66ce68e6e00e6c7361ad686ad68c6cd369b0da3691b8f0d9a6cd8366c6cd86d43678e478e986b4e59a1ad359ac380e6c6e1acd686b3668e1b36366c36a36b11e38d9b1b360d9b1cd86d60e6c73781ad3672c1ab4d9cb0d81cb34da9672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrrlllllrrlllrrll pass_llllrrrrrrllrlrrrrrlllllrrlllrrlr

theorem pass_llllrrrrrrllrlrrrrrlllllrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x79a738371b86d4371e1ad36686b4d9b0e0f8e1e38d69b36073366c7360e6c7361ab5a0369672c6b4d9a38e4d6b466836b166cb1ad39b0d8d9356b471c86d68366c73986b5a1ad68c6b34d9b2c3a3691cd8de83669b4d58366b1cd361b43b1a9e391bc3b86c86b4e59a1ad3966b0e06ada59ca1cb34da966cb0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.r pass_llllrrrrrrllrlrrrrrlllllrrlllrrl pass_llllrrrrrrllrlrrrrrlllllrrlllrrr

theorem pass_llllrrrrrrllrlrrrrrlllllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r pass_llllrrrrrrllrlrrrrrlllllrrlllrl pass_llllrrrrrrllrlrrrrrlllllrrlllrr

theorem pass_llllrrrrrrllrlrrrrrlllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l pass_llllrrrrrrllrlrrrrrlllllrrllll pass_llllrrrrrrllrlrrrrrlllllrrlllr

theorem pass_llllrrrrrrllrlrrrrrlllllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b358e726cb0da8dac4d69cb35871b23b46e273c38d91e70e66c35ab686b68e06b4e59ac1ad3659cb0d86b68cd369639a6e1b46d49ad3668e390d6b4356b460d69cb350
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b34d9672c36369359acd1c72399c6c9ad8ce475b0d9b1c371e1b46d486b359a1ad39668e1b4b39635a73471c9ad68cd0da8dad10
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1f8763647b83ce1ccd80de3878e9d81acd36669b2c0f61d3ada06f71e01ce38d935b4668d6b686b63873370da36a41b6364e6c71c8ecd8738e1e3c36b0dad10d69cb340fcc3a766c0df8e01bd9c0fcc0d6c6d26cd8e391d9c3671c3c66d86b68c07e60f0ee3c1b8f0da878cd69b3435a7361c1e635ad39b03cd8e70736370d5ad00f8e1e336b41ad69cd839a7361b074f34e703ce3c1b8f0d69b3406d62d3658e69cd86c6c9acd68e3900
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.r.r pass_llllrrrrrrllrlrrrrrlllllrrllrrl pass_llllrrrrrrllrlrrrrrlllllrrllrrr

theorem pass_llllrrrrrrllrlrrrrrlllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.r pass_llllrrrrrrllrlrrrrrlllllrrllrl pass_llllrrrrrrllrlrrrrrlllllrrllrr

theorem pass_llllrrrrrrllrlrrrrrlllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrrlllllrrlll pass_llllrrrrrrllrlrrrrrlllllrrllr

theorem pass_llllrrrrrrllrlrrrrrlllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x770d9c36c71d88ee37341cdc35ad06f18f8770e70359a6cb3960d9a6d3658740d5b5a2d3943659a6b68e3936a5870e966738e4ec58d6b686da31cd39b0da3690ea8d5cb344d5ab668b93a517219e548
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrrlllllrrll pass_llllrrrrrrllrlrrrrrlllllrrlr

theorem pass_llllrrrrrrllrlrrrrrlllllrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6bc6c73780e6c73c1b34d9ac0e7a1b878e4d968e9c763641e39359a371d8d90d69acd03b8e1e38e67346e3a6a0733761e635c1e8ddc03761d3c1cdd81b2ce58f1c9ae3340359a6ce586c6c9acd5a38e4734e68dc76364359acd0d69acd1c3659cb1ae39371686d61b5883669b361b46d26b4d668e391b39c8f874c35a72cd0d69acd1c35672c78e4d99a1b5a1ad68c1ad3966a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7e383e31ccd9b1cd80f46f38dc0371e1ad36686b4d9a386cd8e730dad0d6b461ccd9b1cd839b1cd86b5a0e6c6e1b34d9ac1b34d9b0da03c71ad36686b4e6c361b3639b0d6b435ad186b9b1ce0e6c6e1ab5a0e71e1b34d9b06cd366c3681cb358d6b46726d2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.l.l.l pass_llllrrrrrrllrlrrrrrlllllrrrllllll pass_llllrrrrrrllrlrrrrrlllllrrrlllllr

theorem pass_llllrrrrrrllrlrrrrrlllllrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7635b60ed39b07370d83da7381e71b8371e1ad36680db4669b2c734e6c36369359b3471c83719a6d2c73c368da4d69b3471c86ad6839b1b86b35a1acd9a386cd6366c36b0dac61e38d9b1b368366c6ce686d683674d473781ad35672c1b34d9cb0d81cb34dac5a6cb072cd636b4669b2c36a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.l.l pass_llllrrrrrrllrlrrrrrlllllrrrlllll pass_llllrrrrrrllrlrrrrrlllllrrrllllr

theorem pass_llllrrrrrrllrlrrrrrlllllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x798fb0f386cda0f9c1f1c399b4d9a00fb8f03f0f078e366c6cd80f98798d78e98e6f001ec3cc6b6c736037cd8de00e71b36686cda386cd8e6c36b0dad186b66c7360e6c7361ad683c6c73781acd3672c1b34d9ac36803f9874f3639b01bdc7801dee3c07e603f8e07d079b1b839c6e1b34d9b0371c734e68dc763641b39a371d350d69acd03e31ccd9e3478d81af46f07376039bc1cf41ab3963b1b26b39000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.l pass_llllrrrrrrllrlrrrrrlllllrrrllll pass_llllrrrrrrllrlrrrrrlllllrrrlllr

theorem pass_llllrrrrrrllrlrrrrrlllllrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1e635f38dc0ee3878e366c6cda03e61d35cd8e7800fe30ec6bd1bb073798039bb8f007a3a79bb06e039f8c0e66cf1a8f46f01b3a639bc0d69b396073760e7a0e726cb1d8d935c6c83c726cb1d8d4ec6c86b35a079ec1b837a1e1e39356371d8d903c71d3b0eb86b8e0dd8798d6d01bb0f3873383d1d3b603659cb1cce3936c5800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7f8e07d03e871f1e0e71b58399ad366c1ad39b0d83cc6b669cd81e6c73839b1b86b35a00e6798e66cd8e6c0d78d8e6ec07370e7a0d9a734d960379b86e0771e0f1c74cf1c8de1d8d60074f3639b03cdc3706f0f0d9ac734d80f71e07c70e66cf1b23d1bc00e6c7361ab5a1acd68e1b358e69ab0da8dac473c3c366b1ccd8366c6cd86d60d9e391bc3a6b06b4e59ac1ad35672c3600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l pass_llllrrrrrrllrlrrrrrlllllrrrllrll pass_llllrrrrrrllrlrrrrrlllllrrrllrlr

theorem pass_llllrrrrrrllrlrrrrrlllllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1f438
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrlrrrrrlllllrrrllrl pass_llllrrrrrrllrlrrrrrlllllrrrllrr

theorem pass_llllrrrrrrllrlrrrrrlllllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l pass_llllrrrrrrllrlrrrrrlllllrrrlll pass_llllrrrrrrllrlrrrrrlllllrrrllr

theorem pass_llllrrrrrrllrlrrrrrlllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1fbe703f8e007fa1c03e6f6039c6d8e6b03f07d07634d9c723ce1b387335ad0d6d181cf1c8f1d876c371c0d69b2cd603f9c0fa0733b1b1ad8d91d3b43b361b363806bcc6b5b41e69ce0e69b86d07ce3703b8e1e38d69b3403e6c1dc7839e1b507e383cc7335a73601ada38e4da96371e1b51b589ad39b0e36400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.l pass_llllrrrrrrllrlrrrrrlllllrrrll pass_llllrrrrrrllrlrrrrrlllllrrrlr
