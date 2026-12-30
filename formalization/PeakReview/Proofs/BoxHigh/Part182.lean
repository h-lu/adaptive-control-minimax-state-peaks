module

public import PeakReview.Proofs.BoxHigh.Part181

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7989 leaves, numbered 1409428 through 1417416 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ec3cc79b91eb9a0eb473203e1dc3f3639a0eb4730f9a7341d4d980367a3b1871adb89b8a26adb89b28b1be69cd80f1cf3639b00d9cd85d49d4a73639b0d56b48e6c9ac7358d61365b25b20f34e6c1e3f03a878f0ea3669ccd847d87387b0e703e87c1cd6935a39ad31ad03c786cb647336399b0d581d56b4d150f2e4738c6ccd1d68e718d5a1d51b2d92d35365b266920
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrrrrrrllll pass_llllrrrrrrllrrllrrrrrrlllr

theorem pass_llllrrrrrrllrrllrrrrrrllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b8f83ca8d5e8d35a135734d617548de1cdc1b2d353666c6b07972371c36668f2e478f0d86ccd0eb4d0734d639a6b0e3596b242f4a9572e4b935365b266d4c6b42eb4d13944
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1e6c7c3983786adc9a83786ada68734dc6d08fb0e70f61ce07c3f039b31ad1ce5c98d681e3e0da69b4d0dc6d1ce3686ad40eb4d35a68baa4d439a6f90e6c85aae785d926a275a68a73cb90e6cc3b1e5c873660d969a6ccd3583c786c6cb64c6cd1e3c36365a98d9a1d50d69a6b4d19ab6484
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1d7361727529cd8f1d30e356cd44da6a734d6175217527a9528
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e6c7e0f860e786ade278a0e786ade278a1cdc8df341f3439e108fe3c0f8f81d5b3680fe1f407e87c0f8ce68e71b401f0f83ab5a1cf09e3c38d5b3944766c733683c6d86d436e1cd86ad359a1b4d639a6b0c07c3ec0eae66d078de0ea878f0ea356d34479c6d1ccd839b87361ad34d9a0e6c7361ab51b4d3668c0e79b1e3981e6c78d83e1f06ada681e3e398e6c0f3639b078f0d9a6a06ae6c9ad0ba93a94e69ac6cd871ab4d49ab2d00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrlrll pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrlrlr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1cde6c7c3c6039bf8f80f8f0756c83f8781f1e0ecb6400f1e16ad9a26ad9a29f780fe36e00de17527529e3f0356e4d43669cce6a13669ce3685d69a20ef07a87a8d73611f1f40db353726b40db4d4e6b1ad07b0e63c730eb3407cad150ef07a8735c91f1b836d2da6836c72e4c1ea546b9b0ba9394f1b1e361d46d34d9a26cb420
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrlrl pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrlrr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrll pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrlr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b8df40f2a357a364d97484d5e8d4d5d217a548
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.r pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrl pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlrr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrrllrlllllrlrll pass_llllrrrrrrllrrllrrrrrrllrlllllrlrlr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1d4ab6b9a26b9a29d9a770cdae483e1e31f3c0f3c1d6c81d734543c731ec39c1d51b93539b26b421772729d5b343c784e785da485d5b4d4549d5289da69b4d17526a28
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7c7e03abc66e40eae66e41b8fd03ca83f0fbc01f1d7341d7343c78479e0ef43d1b88de69f0e6079a78d83c7c1da6803f439c8de5c8736607d83ec0dc5d26a78f0e365b24d6801e75cd075c8f1e11de0f8da371b40f2d91e3c36039f34f1b01cdf1b1e3601e3c2d5b344d5b253e1f06b4d35a68738da39b1b43a86cb64cd5a900
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.r pass_llllrrrrrrllrrllrrrrrrllrlllllrlrrl pass_llllrrrrrrllrrllrrrrrrllrlllllrlrrr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.r pass_llllrrrrrrllrrllrrrrrrllrlllllrlrl pass_llllrrrrrrllrrllrrrrrrllrlllllrlrr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l pass_llllrrrrrrllrrllrrrrrrllrlllllrll pass_llllrrrrrrllrrllrrrrrrllrlllllrlr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b34f866f310be68a93d8a94
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrrllrlllllrl pass_llllrrrrrrllrrllrrrrrrllrlllllrr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrrllrllllll pass_llllrrrrrrllrrllrrrrrrllrlllllr

theorem pass_llllrrrrrrllrrllrrrrrrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7a956cd3cf07a87a8e7842f3c2ea4ea513b2d351454
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1f5e075e0f507e3f34e6c00f8f81da9aa797239c399a00fe3e01fe1f78007a8d736135cd85d48ed93653cd39b073a873a8e69cda107b83b863f1f601f1f03b34e66d00f34e6d90bb8a93aa507b83b18fc781d8e0f2e4b9350dae689ae4a765b23c6c78d8750e5c99b2103f8f01fc7807a8d736135cd17523b4d39a6b078e63c730eb21cd39a3365b241f1e0eae66d03ab66878f0ea83f0f81e71cd1d8e39a0799a7334371cd86b2d640ea55b4d4e69ac2eb24d40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e69cd83c7f01d43c7f01d46cd3e19bb108
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrrllrllllrrl pass_llllrrrrrrllrrllrrrrrrllrllllrrr

theorem pass_llllrrrrrrllrrllrrrrrrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrrllrllllrl pass_llllrrrrrrllrrllrrrrrrllrllllrr

theorem pass_llllrrrrrrllrrllrrrrrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrrllrlllll pass_llllrrrrrrllrrllrrrrrrllrllllr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ea55b34d9b0b9356cae51454
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1f1f80eaf19b903abc66e41cd8df40f2a0fe60fcf007b86768e784770eda0f34d9b078f0e01ec75cd075cd0f1e11f1e0f37236768e7103bc3d1bc23769cd079b1cd83c7c1b5a01f703f8f00dc59d4a78f0b6b44d69b3617200e6f3639e301cdf7079e0f07cf03e3c1d5b340078f0b6b44d5b3453c7dc06ad95a86cd399b909d8cdb688f3c1e1d5ad0e69cd843a8d5a6b68b394403a956e4d73453b51b4e6c273639e30e36b442dcad13ae53726e2c2e4ed4a9450
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1fc7e00ff60fe3c003d46b9b09ae6c2ea476e26e29e69cd839c70e78751cd366e420f70770c7e3c0f8f075a6cd01ab573459d4a0f70770c7e3ee00f8fb807669dc336b9a201e69b36e21771527715286d7344d73453b34ec66db441cf18f7079e0f03ca87c3c63f1e07c783ab6680eb9a2a372729d5ad0e784f1e16ad9a88420
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.r.l.l pass_llllrrrrrrllrrllrrrrrrllrlllrlrlll pass_llllrrrrrrllrrllrrrrrrllrlllrlrllr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f69cd81d7360f507cd8dc0ee3eda01da6e2c78dc4e717200fe3c07fc1f9801e35b44e5cd85c8ead9ca1cd8e6c273c63e1dc30da8d69b369440
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrrllrlllrlrll pass_llllrrrrrrllrrllrrrrrrllrlllrlrlr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x79a73683c7f01e543c7f01d46cd3e19bcd108
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.r pass_llllrrrrrrllrrllrrrrrrllrlllrlrl pass_llllrrrrrrllrrllrrrrrrllrlllrlrr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l pass_llllrrrrrrllrrllrrrrrrllrlllrll pass_llllrrrrrrllrrllrrrrrrllrlllrlr

theorem pass_llllrrrrrrllrrllrrrrrrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6f9a73603c73eb703adc1ea0f71be69cd801f1f9a73600edc4d94f34e6c1bc3a86e3a8e69cdb884003673617527529cde839bcd3e87a300e95734f878c2d6ce513b939450f46f09bc2ea479b1cf183c7e06d683c7e7806adc9d2873363b867a8e784213d1bc26f0ba91e69f43d183c7e7807749d283c7e7807749d286cd3cf07a87a8e78421752ad9a79e0f50f51cf085ae785d49d4a279e17527528a20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.r pass_llllrrrrrrllrrllrrrrrrllrlllrl pass_llllrrrrrrllrrllrrrrrrllrlllrr

theorem pass_llllrrrrrrllrrllrrrrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l pass_llllrrrrrrllrrllrrrrrrllrllll pass_llllrrrrrrllrrllrrrrrrllrlllr

theorem pass_llllrrrrrrllrrllrrrrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6cf61cc38d6dc4dc5135b7137145c8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l pass_llllrrrrrrllrrllrrrrrrllrlll pass_llllrrrrrrllrrllrrrrrrllrllr

theorem pass_llllrrrrrrllrrllrrrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ec3c7f878c7a37cd007e1cc737cd00f1c6e4e53e6873c273c2ecd101f8e79b1ef03bc1ea00f70770fe3ec03e3e06d9a7363680f9f2e41cde5a01de1cdc0e7398d68e6cc6b4000f8e79b1e3980f878f8e63c73401e3e0f363de076381f83ef00d5ea35cd84d725c81f0f835734d60e66d1d8e39a1d507f1e076387e39b03b91cc0fe3c07f1e01b65b23c6c78d8750e5c99b239b4b691e363c6c356a1cb9336603e1f0734d6399a6b07638e68ec71cd0d65ad2000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f30ec79b91eb9a0eb9a1cf080
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrrllrrrrrrllrlrl pass_llllrrrrrrllrrllrrrrrrllrlrr

theorem pass_llllrrrrrrllrrllrrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrrrrrrllrll pass_llllrrrrrrllrrllrrrrrrllrlr

theorem pass_llllrrrrrrllrrllrrrrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7b87a1e8d9cd847f07e7803e33748f3c1ecd07b3439a736103e33723b1ea1cd90737a0deb40e95734e62ea4d4037cd39b01bf5e075c3d41f8f03ce1d5a801b39b0ba93a94dbd06f9a78e601d2ae69cd85dc9ca2769a287a3784de17523cd3e1e3078fcc0ee93a5078f83b4d43669d8e39a109e8de13717523cd39a1e3c3b21b3356a42ea55b34d9a2eb24d440
  decide +kernel
