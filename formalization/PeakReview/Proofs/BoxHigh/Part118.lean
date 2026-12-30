module

public import PeakReview.Proofs.BoxHigh.Part117

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7857 leaves, numbered 914398 through 922254 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllrllrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7c70f1c6cd8d9b0399b3c68f1b81ce639bc0d69b3580e9ae6c73e01e6ec1b837a1e1ce4d58e99e36403669b361b1b49ad359a3391ce639b0d69b3435a6cd61c369b2c76364d71c86d686b5a20d9b1cd86d61b5a26b4d9cb0d8d91cd8de0d69b3583669b361b0f1a6d1b8ec6c86ad686b359a381ad3966a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllrllllllll pass_llllrrrrrrllrlrrrrrllrllrlllllllr

theorem pass_llllrrrrrrllrlrrrrrllrllrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ccd5cd0d69cd870e673619d48f3639c1cd8dc356b41b8f0d9a6cd8366c6cd875035ad68b4d439669acd68e3936b1618ea55b363e1cc3ca8d5ab3944d6e4e51685e548
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllrlllllll pass_llllrrrrrrllrlrrrrrllrllrllllllr

theorem pass_llllrrrrrrllrlrrrrrllrllrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x78cde6ec1b81dc783c71d3b0eb61b38e0de70798e66d801be30f31af46ecdc07379800ddc707c70e66ee0f31ad83d1bae007a3a79bcc1b806f43c3c726ad1d38ec6c83c6a7391bc3b1b21ad359a0dd879c399c1bcc3a6b5b01b2ce58e671c9b68b41b2ce58d71b26b63390dac0e66ec3cc6b83d1bae01ec3a760e6ee03659cb1e364d719a07379c0e7a0ed86b631b3c363691e70e66c399ad39a1b4e68e03ae1ae31e3368da4798d6d0ed39c1b4dc381acd369672c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7e8783c71e6399b3639b035cd8e7c0736370d9a6cd60379c6e0771c3c71b39c8de1d8d400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllrlllllrll pass_llllrrrrrrllrlrrrrrllrllrlllllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f9874f3639c073f1c037ce3c07e606b69cd839a7361b0e6c6e1ab5a1ad3668e0f38f06e3c35a6cd078e366c6cda0d9b1cd86d68037e3078799b8371e1ab6683c71b6686cce6c30f31ccd9e351e8de01af1b1cde039bc1cf41b34f1b26cb900771c3c71b36367340e66cd8f46e078e639bb0355b3940e9ae6c73d8079bb06e0e7a1e1e364d6723a787636403669b36871d62754b1e3a639bc0d69b3960d669b3961c3c726cb476358ec6d21d46ad66880
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllrlllllrl pass_llllrrrrrrllrlrrrrrllrllrlllllrr

theorem pass_llllrrrrrrllrlrrrrrllrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllrllllll pass_llllrrrrrrllrlrrrrrllrllrlllllr

theorem pass_llllrrrrrrllrlrrrrrllrllrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6f43c3e38733669f0e606b669cd839b1cde075074f37c0e7a03cf0dc1b8f0f1b26ae46eb60eb8738e003cc6bd1bc1cde601e6c6f40e7a1b8739394ec6ba1e8d7101bb8f03e3873376781e70e66ada07cc3a79b1b8006e368e6f03ab4d0e55e364dc5c84d5e364d617548e7cc1b8770dc4d9723cc6b61d6c369b1c0763998d6d1b623a768767839c70355b4b396074ed83e1af08df1c1e635ab9b00e956cf0ea36b44f3458366e19c9d4a7335b4356d18e69cd8746d487500
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e6ee3c073e6039bcc1b879c6e0dc786cd366c0f1c6cd3678d906ce7237874c35acd03e3873367391e3606bd1d3c1cddc039bb073d06ace58f1c9b33400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllrllrllllrlll pass_llllrrrrrrllrlrrrrrllrllrllllrllr

theorem pass_llllrrrrrrllrlrrrrrllrllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6b7c1e3711f30e9ad73600f9c1e635b9a07a379c6e01af0ba93a535ab9b073639b0ea1cd370ea35b3440f46f41cdf1c06cba4e53ad8733c3a1b38e3b241af30d6e135e17523b8f078e356cdc81ccd5cd83669cd87540f668b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllrllllrll pass_llllrrrrrrllrlrrrrrllrllrllllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6f9bb3c06f600fe380
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllrllllrl pass_llllrrrrrrllrlrrrrrllrllrllllrr

theorem pass_llllrrrrrrllrlrrrrrllrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllrlllll pass_llllrrrrrrllrlrrrrrllrllrllllr

theorem pass_llllrrrrrrllrlrrrrrllrllrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1af5c1e70e66d07cc3a769ce00f9c1e635ada07a376780738e3936c58d6d86b689cd370d8d903d1bce3c073e606b69cd0da7361c39b1b86b5a1ab5a30f38dc1b8f0d5ad078e3669b360d9b1cd86d01e69b8399b86c371e1acd686b4d9a383e3878cd69b341ccd9b1cd839b1cd86d680d9672c6b35a33936a580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f438ec6e27338e474d6c3ad86b8c0ec6c763691ed0ece1ce381ad3659cb03d6c1d9e0f1c6d41f8e0f31ada73601ad8cd3a58e71b46d49ad39a38e41b38e3936b16399b61ada2734e6c36364356b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllrllrlllrlll pass_llllrrrrrrllrlrrrrrllrllrlllrllr

theorem pass_llllrrrrrrllrlrrrrrllrllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7a3a7e707c70e66da07cc3a79a6e0037bf1c0fa00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllrlllrll pass_llllrrrrrrllrlrrrrrllrllrlllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ff30781f1c399d35b683b61ccdc30dd9e07c70e66b366801f30e9f9874f3639c073771e000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllrlllrl pass_llllrrrrrrllrlrrrrrllrllrlllrr

theorem pass_llllrrrrrrllrlrrrrrllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllrllrllll pass_llllrrrrrrllrlrrrrrllrllrlllr

theorem pass_llllrrrrrrllrlrrrrrllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f878e47b37c03b3f01e3e835e371365a00f878f1b607ce0fc386bc78e47b0f361ce3801cce93a53e1f607339c9b2c1b6399cb43a8739394f31ae1e8d6c43ca8d5b2ce5103e1e39d81f30e9e6e47b0e9ae801cb9394f1c6b9a6c1b4d4de878dc43a86cd3e1ce43a3e2cd1078db0db18db1748d78e723d9e079c399d01ee0ee1b3a0f98798f34e6c0396678e3ac36b44d5cd17207b83c6b0f47adc03956ce8d7344db168366749d29e69ce0e6c6e1d90dc78751ab6688795036d71726a2d340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllrllrlll pass_llllrrrrrrllrlrrrrrllrllrllr

theorem pass_llllrrrrrrllrlrrrrrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1fedc07f47b607f1e0003ffa1c0fa00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllrll pass_llllrrrrrrllrlrrrrrllrllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1f98798fc3c723e7c079e0f1c6b66801bfc70798d7c3c6a39bae007a3e6f306e000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllrllrl pass_llllrrrrrrllrlrrrrrllrllrr

theorem pass_llllrrrrrrllrlrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllrlll pass_llllrrrrrrllrlrrrrrllrllr

theorem pass_llllrrrrrrllrlrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x79f0f1dc039f701b3b86d8e86d8e8db1039f6c06cee1b6386d8ce9073723b86e373606f8373439cdc36721d40dd8b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllrll pass_llllrrrrrrllrlrrrrrllrlr

theorem pass_llllrrrrrrllrlrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrrrrrllrl pass_llllrrrrrrllrlrrrrrllrr

theorem pass_llllrrrrrrllrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrrrrrlll pass_llllrrrrrrllrlrrrrrllr

theorem pass_llllrrrrrrllrlrrrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1dc3cdc0ee63e1d8e41cdcc35a6cd03cfb01de3473b0db86cc07c6d86ce6c371c1dc36737039c6d8e6ce41b8de30d6b403c7639b07b0f386cd6d01b2d3658dc6c6c9ad68e3900d9cd86d1b526b4d668e391cce71c8ec7386e368db10d69cb3435a72cd61c3659cb1b4e68e364d6b46686d46b5a20
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7e1dc366d07b83cf81ce369cd600de3b07c3b1e701b8e4dc5a366d86e31b36c3636903d8798ee378d01e8fd8770d987b0e9da006e369cd0e6d870e6c733c721b5a1ad68c399b4d963a6a78e41cd8e78d90d5ad07c3b1b88f70798d6c0e59a6e2ce583966b1b334da586d01e70dc6d0e6e1b35a1b39a383b8dd8d07370da6cd06f837b80d672c78e4db160d9cb1e393719a1b580d9672c6b359a33936a580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x771bc780e6f0734d9cb0373b078ec79c0734e58d9b46c9cd8e39073968ec731b36364356b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlrllllrll pass_llllrrrrrrllrlrrrrrlrllllrlr

theorem pass_llllrrrrrrllrlrrrrrlrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7e7e00ff703f3ec000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlrllllrl pass_llllrrrrrrllrlrrrrrlrllllrr

theorem pass_llllrrrrrrllrlrrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrlrlllll pass_llllrrrrrrllrlrrrrrlrllllr

theorem pass_llllrrrrrrllrlrrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7f381f71e3b1b6003ec1f701d8e6d0dc6b68736383cdc1b8da7341cfc0e6b1ce4d960db1cda1b500
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrlrrrrrlrllll pass_llllrrrrrrllrlrrrrrlrlllr

theorem pass_llllrrrrrrllrlrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x79f6039c7368e71cd8d9039f701ce3b86cec1b8e8db441f0f1c8f1dc1e6e0dc6d0355b8ce4e940
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l pass_llllrrrrrrllrlrrrrrlrlll pass_llllrrrrrrllrlrrrrrlrllr

theorem pass_llllrrrrrrllrlrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrlrrrrrlrll pass_llllrrrrrrllrlrrrrrlrlr

theorem pass_llllrrrrrrllrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7f3ed801ffc3c7383dc1e6e0dc6ce6801fe6e077c1f603e1f41b3963c726cb407f83c0f8e1ae9ac763647b0f3873380000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrrrrrlrl pass_llllrrrrrrllrlrrrrrlrr

theorem pass_llllrrrrrrllrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l pass_llllrrrrrrllrlrrrrrll pass_llllrrrrrrllrlrrrrrlr

theorem pass_llllrrrrrrllrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1df80ecf1cf0738dc40ecf1ce1ce3c41b3dc1dc371d035e2e4d40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r pass_llllrrrrrrllrlrrrrrl pass_llllrrrrrrllrlrrrrrr

theorem pass_llllrrrrrrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrlrrrrl pass_llllrrrrrrllrlrrrrr

theorem pass_llllrrrrrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r pass_llllrrrrrrllrlrrrl pass_llllrrrrrrllrlrrrr

theorem pass_llllrrrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrrl pass_llllrrrrrrllrlrrr

theorem pass_llllrrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrl pass_llllrrrrrrllrlrr

theorem pass_llllrrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrll pass_llllrrrrrrllrlr

theorem pass_llllrrrrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e34e4d535a5a98d4e5a66aa93355aa4ab554
  decide +kernel

theorem pass_llllrrrrrrllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel
