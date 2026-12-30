module

public import PeakReview.Proofs.BoxHigh.Part113

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7762 leaves, numbered 883171 through 890932 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7393658ec6c9b38d90d6b4356b463966b1ad8ce4da961d1b523a7875b0d7186ee0f8e1ccda072cd635c669b4b06cb39639c71c9b62c36a1e38da36935a7361c6c8d6d39a1b4e70e1cd8dc35ad0d5ad1835a72cd435a6cb3961c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ae6ec1cf40e6e86e1e393658ec6a763640dc78798d6c35ada1b3638375b0771e0f1c6d4074ec3b386ce38379c1e6399b603659cb1b38e3936c580ee3c1e38dd879c399c1bcc3a6b6c01ccde61e635b4e6c07a3771e00f474f34dc0737c701ccdb0db1369ce1b1b23b4dc1b3c361b8f0d66b4359ad1c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlrll pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7a3a79bb06e039be380e66ec3a6d839bb38078dd839bcc0d5a6cb1d8d939c71c81cdf1c0e7a0eb61b38e1ce3a8dad11f1c399b68366d39b0734e6c3603ce1ce387335b435b461d8d6b683cd37073370da072cd4db45a6cb01e6ec1b837878798d9c35b686b630e75b0767839c6c0371e1d3734dc0f38dc1b8f0d69b340df1c1f1c399b3639b006ecf03e3878e35a6cd037987635cd8e700e66e1b1b49ad3668e391e38d69b3435a73470e6c7361b5a1ad68c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlrl pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrll pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e38d5b360d9a78d8750d9a7361d46da7288d78de0e6f301cddc0e7a0f1c9cb1e70e67683679a1ae6c301cdd8370f1c9cb1d8d6e6836d86b70c0ec6ce86ba3b11bb3703b3c1e38d6cd01ab5b86752752c0356acf86e26e2e90e3d4a93d2a5836d35169ca770e71c399d1da23a6b66c1e69b8371e1b580d5ada3393a943966a6cd8e3936b161d0f3169a9b8f0d6cd0d69b361c3669ce61c75a21d4796688750
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x74f363703b8f06e3c356cd80df1c1e6399bb0e9c39bce0039a73871d989d62c6e3c369a6f0f1b20d9b91bc3b1ac1b966a0d9b91e8e7a06d97272872b3746d26b8b90e039c786ae66c1b34d9b0ea1b34de1e343a8dacd44733678d91e8de03674c73781ad3672c0e6ee0737981ace4e963b1b89ce38d9078e4dc58ec6c9ad8d90d5ad01ab572cd61c72752c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.r pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrrl pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrl pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllrllllllrlrllll pass_llllrrrrrrllrlrrrrrllrllllllrlrlllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1bd668b35169a8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b8e369a6e39a0d9b46e8e7079668366c7387646ab69a30de370dc1cf0f0e6b1ad1cd8e6078cd99b34366c7361ab640ea55ad34e6c6b0ea36b344d9683956b8d935a19d49d4a74d6366c371b0d669acd8359ac6b361d43596cd1c6ad487950
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x74d73639e80f363706e3c369a9cf0f1e203771e07c6396ec3a6b60f1b8039b1cdc1d46ada7289ab9a6a2e91bd0f0f1b26ae474f0ec6c83a69e391bc3b1b306ae59a0de1e3646e8e7072ad9c6c9ad06cb4e535a6a6cd0ea039b86e1b3539a6c1b358d9b0ea1ccdc8dd876399c0f2cd0d5b2ce5861e38d9e3646f0e9ac0d9d8d47a3781ad35672c0dd1cec1cf06cce4d963a6a6cd06b8e4d963a6a6cd0d5ad01d2ad69cb351c726d68b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllllrll pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x78f13c58f387337341ccdcd0d9cd8703d4a8d5ab9b0cea4ea584d5b39c38ea4ea585d48
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllllrl pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllllllrlrllrlllll pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6d5c9d28b9394ebc1ce3a8738ea37344798d9cd8e6e035cd8e70736370d5cd3406ad673619d49d4b06d9a2e4e539b1cdd06ae727286d353b1ac6b8e90e86d3539c7343a3cb3443a86e68b9353719ab646cb668e1b4cd0ea3d92d3510
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ccdc73478df00f46f0737981cad3d86bc26e2e9039bc1cdd06b34f86e26cce9078f13c58f31adcd06b730da6e1c0f4ac0f37983781cf4370f8e1ccd673606cd9cd839b1cf075074f3783703cf0f06e339a9b46ec39b001b8ce9ad9ce0758d99c1be30e9b5a03771e07c635b339a06e8ddc60736370ea3573361356c97235b3639b06e3639c355b4d07338d8d5b2600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllllllrlrllrlllrl pass_llllrrrrrrllrlrrrrrllrllllllrlrllrlllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllll pass_llllrrrrrrllrlrrrrrllrllllllrlrllrlllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6dc5c9ca2e4e5366d86da2734dc38d91d9b836786c3c71acd686b4d9a381ab659ca1ab4da59cb0e1b668b4d4d9b1cd86d61b5a26cd3672c38e43a8ead10
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e38d9ce46f383cc6bb00dd876399c1e8e9d6c072b399c726b62d03761d35c1cdd9e01cacd761adc26b70ba906b8ec4ec58ecf06e3c36a1e38db3435736183d2a0d7a3766e039bce01cdf1c0e7a0eb61ae31b3c368da91e70e66d0e66b4e686d39b0e01cde60dc3b8f078e356cd0738d5b360d9b1cd8750798d73639b035cd8e6e81cdc370d9a6cd5803cc7335a73606b9b1cd839b1ce1ab5a074f363703b8f06e38d9b1b3601ad39a38e4d6b45a39b1ce1ad686ad68c6cd4e66c368da900
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllrll pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1bb8f03e38738dc7391bb0e9ec00de61d8d737c7039bb0039c6e1ab9a6d06d34de1e3710ea86cd37878d90ea8db2e4e511e38ddc1dc399c1bcc3a6b9a738037987635ae6c078ddc780738e3a4ec58d6d39b06d370e1cd8dc36b4356b4603d1ceb701cdf1c07338ec4f3163cd3706e3c36cd06e3c36cd0d5b368606d6e0e66e1d43678751b6688f8e1e38d9b1b3681ccd9b1e3703c731cde06ad9ca0356ad9b0cea4ea9600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllrl pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllrllllllrlrllrlll pass_llllrrrrrrllrlrrrrrllrllllllrlrllrllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x770d98d99d23a6b9a7381e69b8371e1d9a036b9a2e4e50e95a736370ecd0d5ccd84d5b3685d4870e9669b8f0ecd0d5b3686356cd86754871ea9588
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllrlrllrll pass_llllrrrrrrllrlrrrrrllrllllllrlrllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x771e0f19bb8f03b8e1e38d9e3646ec3a6e00de61d35cdd839c00d6f8c3a6bc6c7380f1ba06e8e79e1c0e7a0e66f0e6a3c6ec07a39d839ba0d972729d8d66359a07370f0da69cd8d839ac6b46e39a1b5a681e71c3c674d8e68dc6c0d6e3639c1e3639c359b1b3400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6b9bb81cf40e6ec1b875e0e71d4399d1b9a23cc6b9b1cd81ae6c6f039c6e1ab9a68037a1e1d8e67435d1b988e9e6c6e0771e0dc71ab66c01d36b703b3706e3c3a837c707c6399b368f1b8037345c9ca6e3c356cd0d9a6f0f1c8743669b8e68751d66880
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrlllll pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrllllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x73771e039ba0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrllll pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrlllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x72dd1d3cdd83701cdf180
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrlll pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f1c399bcc3cc6bc6ebc07379803d1bbc3c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.l pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrll pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrlr
