module

public import PeakReview.Proofs.BoxHigh.Part041

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7843 leaves, numbered 325237 through 333079 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7379e03c73e380dcdc39b078f0e6c6b4734d81e3c39a6c6cd0d9b1b361b34d41ce6c734371cd86cd350db1cc6ac6cb340f3c1b3c731cd81b3c6c6cd839b1cd86cd3641f1e0dc6cd8d90e71b3351cd34d81b8e68d9b0d66c6cc35a6c6cd1ab0d9a6a6c6acc3669a9ab1ab346b3603e3c1b366c6cd06e3669a8e69a6b0798e66ac3669ac1b36364d58d59a3666c3666c6b41cd8e68d963666a68d59a6b0d669ac6cd0d66c6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d8dcdc39b80dcdc39b81e37839b1b34734d603b8739b878d81b39b1cd839b1cd86cd8d9039ce878e706e364d5a359b1ac1d8d936668e6c6cd0d5ab41cd63668d9a6b0d669b30d69b1b346c1b8e68d9b0d69b1b343669b1acd1b2d0d669b26ac6acd03c78738d9a8e9b1b341bb0e9b0dc7343659a9b34d81b8e6c39c6c3669b1acd0d9a6b1acd86b3506f0e6c39a6b1b360e71b1b361b34d4366c6cd1ab1b2cd06ad359b0ce4da963669a9b1b26b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cde0e6ec0f8f06cd9b46cf1a06e37876346ec3b1cc0e6f078e741acd4e5c9ab01f1bc0e786ec3b1b30e7473603c7873a39b0e71cd06e39b0dc734359a6b1acd803c6dc73701b7873780f1e1ccdc8f1b1b340763737439b80e7370e6c1bc39b83a6c6cd1cd358073639cc356ad0d69b3944da6cb1d8d9359a1b1b588f1ce86e39b072cd4d669ac1ce4d58d9a6b0da873635a3669b0d69b2359a6cd180
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrrrlllrrlrrrrl pass_llllrrrrrrllrlrlrrlrrrlllrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrrrlllrrlrrrl pass_llllrrrrrrllrlrlrrlrrrlllrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrrrlllrrlrrl pass_llllrrrrrrllrlrlrrlrrrlllrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrrrlllrrlrl pass_llllrrrrrrllrlrlrrlrrrlllrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrrrlllrrll pass_llllrrrrrrllrlrlrrlrrrlllrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6cb353572b45a6d4b0c
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad3659a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b4d98d66c366c6b0d669acd0d69ac6b361b0d66c6cc6ac6acc359b1b346cb1b2d346acd358395a6acd60da966a6ccd35870
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1cf0dc768dc46ec3b1b380dd876386e8e6d81cad3659b2c0f473ac1bc3b1b07338e4d658d9a6a6cd0768d64d99a8da6b1acd0d5ab40f1e1cec3a6b0e6c6cd06f0e9b0dc7360d99a9ad1b34d606e8e6c371b43669ac6b360d9b1ac6b361b34d40d69cb345a6d4b1b2d358d9a6c3636b135a6a6720d59cb1e39365a1c6d49ad359a8b91b4d4d9a3669ac356b43569acd18d669b26c6c86d60
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrrrlllrrrlrrll pass_llllrrrrrrllrlrlrrlrrrlllrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x73639f0359b3435a6cd8639a6b1d33c6c86d46ad688dc786cd963c6a6e41ccda367636436a1bc3b87323770798ed03569b2ce583659ca6b3936c587035a6cb350e59a6ae568b4da5870e59a9b8b4da5871b26ae568b46b6369369cc6723b4d1b3386cd350d6b4359cb344d659ac6b34d61c6d486d46ae5688
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrrrlllrrrlrrl pass_llllrrrrrrllrlrlrrlrrrlllrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrrrlllrrrlrl pass_llllrrrrrrllrlrlrrlrrrlllrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrrrlllrrrll pass_llllrrrrrrllrlrlrrlrrrlllrrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x72b4db459cb0ce4d6b458e69b871b26ad68b478f0d6b4359b344d9b1b36871b521b51ab95a26d2cd4d69acd45c9b52c38d90da8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b58b394e59a6ad68b4da9619c9ab568b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x73cd8de03bd0f078e366c6cf1c80e6f1bc06f86dc0f1e1cf0ec6c8e761b4d600e6c7361b51ab5a26ce539c9ab0e3691cde0e6ec0d69acd960d9ac78e4e5a1c3b1a738d91d8d98d99a1ab5686b4d59a883c786b4d9a1b34d9b0e1b39c8f1d30dad0d66b34478f0d9b1ccf1b20e731b8f1a1ab568371cdc1bb0e9b06cb35365a6b06b4d96366a6b43606ad36a59ca0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1bd0db83ce37078e36a1ce35a6cd0d9a7361c1f1c366b4d9b0366cd8d9cd073639b0d6b403cc769cd079b1cd8371e1b5073cd8dc0ee3e078f0d9a6cd806ad68b3658e69cd871b526b4d9a2e40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrrrlllrrrrrrll pass_llllrrrrrrllrlrlrrlrrrlllrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cdd9e039f8e035c6d26d398b91d6d0d9b18dc786d1b5a20eb61b389e38d8da479e0e66d0d6b39a1b4e6c306ae5683e3c1ccd5ad06b669cd839b1cd86d0798f3639b03cd8e6c1ce370d69b3501b52ce535a6cd86726ad68b06d39a33936b1639b1b86d46ad689b34d9b0e36436a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrrrlllrrrrrrl pass_llllrrrrrrllrlrlrrlrrrlllrrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrrrlllrrrrrl pass_llllrrrrrrllrlrlrrlrrrlllrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrrrlllrrrrl pass_llllrrrrrrllrlrlrrlrrrlllrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrrrlllrrrl pass_llllrrrrrrllrlrlrrlrrrlllrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrrrlllrrl pass_llllrrrrrrllrlrlrrlrrrlllrrr

theorem pass_llllrrrrrrllrlrlrrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrlllrl pass_llllrrrrrrllrlrlrrlrrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrrrllll pass_llllrrrrrrllrlrlrrlrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6d4
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6d2ce536786726b5a2c38da9359cb345a371b61b51ab5a26cd366b0e3647370e6e0d69acd60d9a9cd35870e69b34734d86b51acd9a21ab5686b4da966a26ad5a2d3658d9a6a71b26ad0e36a436a3572b44
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78d8e6ec0e569b39436729ce4d961c3c6c9ab91d8d636d1b621b586b396688e6ec1cddc078d9371636d87389cf0e36a41d8d4dc6c8ee1b386cd6d0d9cd10d5ab41d8db436d39a1cdc383cf06cda73606ce6c6ce6839b1cd86b5a039669ab668b4da960d6c5a6cb1cd39b0e36a4d66cd168703569b52cd436a59a9ab4da59a8b936a5870
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrrrllrlrll pass_llllrrrrrrllrlrlrrlrrrllrlrlr

theorem pass_llllrrrrrrllrlrlrrlrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6b4d9a33936b16366c6cf186d46ad5a26b34da6cb0e36436a356ad139669ab568b4d9619c8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrrrllrlrl pass_llllrrrrrrllrlrlrrlrrrllrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrllrll pass_llllrrrrrrllrlrlrrlrrrllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ab4da96728b936a58d5a6cd961726b5a2c78d939c5a36b687389e3c38dac436a3572b44da966a6b4d9a2e4dac5866c86c6b5a272b4d5cad166cb0b90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ae568b4d9635ad1672c6cd4da6b0e364d5ad16871b526b4d966a2d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1dc39cdc3c7380d9cdc3c7307370e6c39a6cd1cd3603e3c1b371cd1b3606e366c6cd839b1cd86cd35037878d1ba39b06b4d66a1acd4d69ac386cd358d69b0da8d5a91b8da399b0d66c6c8d66c6cd1b0d9a6a6c6cc0de1cdc1b4d639a6b41ccda39a6cd0da8738d9a39a6b0d5a6cd0d669b347073639b0e69b1b3439a6b1b346b350d9b1b26ac6acd06cb34d5969ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1cdd839bcf00de37078f0d69b341e3c366c73368366c6cf1a1b506e6f073703c7c1b4d63a69b340f1bc1cd3668e6c6b06e8e68e71b43569acd00ec6e6c7360739b1cd8371cdc1ad366a079e0d9e398dc73603678e70dc7341cdc39b0e69ac6b4d806cd366c38e4d5ab458d9b91b8e686d61ab59a26b35359b0e36a40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrllrrrlllrll pass_llllrrrrrrllrlrlrrlrrrllrrrlllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x737439bc0eb61ce278e38da479e0e71b4371ab5a1b4e6c303cc7875b4366c478dae6836d39b078f0da81cad36c59ca0e6e69b81b71b83c786ad681d8dcd8e6c0dcdc39ba078de0d9a9e34d601b4e68b936a58e6c73986d1b5a26b4d9ac339078f0d8da935a6cd19c8f1e1acd9a1ad366c31b36399cd436a35ad10dac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrllrrrlllrl pass_llllrrrrrrllrlrlrrlrrrllrrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrrrllrrrllll pass_llllrrrrrrllrlrlrrlrrrllrrrlllr
