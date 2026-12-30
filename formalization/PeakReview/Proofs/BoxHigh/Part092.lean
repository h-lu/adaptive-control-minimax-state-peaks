module

public import PeakReview.Proofs.BoxHigh.Part091

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7998 leaves, numbered 713088 through 721085 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6e3c3a6b876c3711bb83ce1ccd80de1d8d91bb0f31ad81cb34dc666cb0379c1e6399acda07a3a79c6e01b38d8d9359b471c8d9b3686cda38736370dac36b181ccd8d935b471c8d6cd86cd8e1b8f0dac36b1835a72cd60399ba3a6d9b039be38078dd9c0e6f3035b1b26cd8e391d9c39c70e66da1b6301cdf1839e0ee3c1b8f0dac1e335a6cd835a7361b0798d6cd39b0373638738e35680f8e1e38db07335a7360da7361b074d6d3983b31ccd581b58cd3658da731b1b26ace3900
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrllll pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x78e379c1f1c399ad39a06ec3a6e6c6e00de61e635b3681e8ddc780738d8d93673471c8d6d3986d3638738dc36b436b46037474f363701cdd07339b1cd839b1cd86d6839b1bc1b34d9ac1b34d9b0d83ce3c1b8e3669b36073366c7360d9b1cd86b4d9806b9b1b839b1b86d68371e1b34d9b06b4d9b0d83e31e33669b3606b66c730e6c6c6b4d40dad19a6cb1b34d9b0da36935a6a71c80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1cdd8370f3873387336c36c61d35b60ecdc1b3c3603cc6ce1adb0db186ee0ecf0738d81cb358db19a6cb03a6da6e0771b8371e1acd681be383cc73366c73601b4e70d8d9359ad1c72371c6b35a1acd68e1b3639b0dad0dad181b370d8d9359ad1c72399acda1acda3873639b0dad0dac60d69cb3580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrllrll pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1bbc3c0ee3c1e38dd9e07c70f1c6b35a06f30ec6b9b1ce00379874d73771c0e7a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrllrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrlll pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x73d0dc3e31ccd9e3473701af46ec1cde6039bb073d06cd963b1b26b8e4074f3d0dc0ee3c1b8e39e1dc37186ee0f31b36003cc6b9b1cd81ae6ec1b839e86e1b3658e99e3901bb8f03e3873378763661e8dd801b398e6c35a6cd60d69b361b0d9b2c74d4f1c86b5a1ad68e0dc78734d58d9e390734d8d9e390d5ad06f0ee1b30dd874d6c0e59ac6ccd36583966b1acd36586d600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrll pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cd39a371d8d90d5acd0d69acd1c3659a6b8e4d719a1d1d623d1bc1cdd81ab3658ec6c9b38e41ab3963b1c9ae390d6b41dc3670e66d1b48e9b68767836786c0e59a6d2cd960e59a6d2cd961b40d5ad68ce4e960
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x79e1b839e87878e4d5a371d8d90371c73363761cd41bc3c7237474ed80d5b3393a503cc733761d3b0737601ae6ee073d039bcc1b875c35c70e6746d23cc6b6c1ada6e0da6e1b00369a74f0e721d1d6627952c6ec3cc6b839bae03659a9ad8d93671c720d966cb1d8d9371c721d683d1b6278b47c70e66d8366b9b06d39b0e07b16686ab6c59cb0c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrrll pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6f30e9ae6c73c039bb8e03c66cd8e6c1b3639b0d6b41e3639bc0d56ce58359a6cd61d06b9b1b839c6e1b34d9b0371c74d4f1c8de1d8d906cf1c8de1d350d69cb340399b3639b073639b0d6b41cd8dc3669b3583669b361b41dc78371e1b34d9b03c71b3c68f1b06ce68f1b0d69acd01ad68cd36963669b361b46d26b4e59a363640
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlllrl pass_llllrrrrrrllrlrrrrrllllllrrlllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrllll pass_llllrrrrrrllrlrrrrrllllllrrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b34d66c6b0e8eb344e5a3669b1acd86cb661b34d98d86ad4cd983cac355ab38e4d61355ad345d48d9a6a6ac6b361b34d61b34d6366c1b334d68d9a6b06b34d9a3669b0d5b3606cd36359b0d5b2365b31c0db59a2d350
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6b65a6a2e4e5356c99b31ad1ab3636636686ab5a686b4d366c6b0ea1ab64cd90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6f8c3a6e6c6c0e6e83719cd36366c1cd36366c3666cc1cd398da8d96986e698e666b0d6c6cd0396cd8e6c1b36398d9a6a1ce38d968d59b0766366c35b1ac1b34d93563566c3666c359a6b1b3603ac73361ace61ce8e6c1ccd358d66c6b06ccd635a359b1ac3596b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1af46e1ce0e6e1b86cd98d68e9ac7340dc66ccd9b073363c6c356b20f26b7473873c06e71e0e71c6d34d9b00d9a6c7363586d91aad69a386d3346e39a3c6e0d666b4d0e669b1cd8d686ad90d5b266d303ac6ce1acd873ac3c6b06cd363666c6b06ae4ce635a3666c6cc6cd0d5ad341accd69a368d5b261e8dc39c359ac6b4736358369ac6cd1cd8d86cd36359b039b1b1b361ab646b33668da0752cd3596b346c6ad931b340e5c9c6d4c6b46b68d97270e6686b335a686cd3636a66c6b0ea0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrlllrrl pass_llllrrrrrrllrlrrrrrllllllrrllrlllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrlllrl pass_llllrrrrrrllrlrrrrrllllllrrllrlllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrllll pass_llllrrrrrrllrlrrrrrllllllrrllrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ae59a8b9394d6b4669b4b1acd4d66c368da4d69a9c721ad686ad68c72cd4d99a6b0e8da90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ba370e7835a6b1b34736358366c6cd1cd361b34d8d9b039b1b1b361acd8d9a1b363668d99a0e66cd8e686cd8e68d9a6a1cccd58d59b03669ac6b361ad36686b4d98e1b335358d986cd353563566c3669ac0d9a6c6cd86b4d91ad35361ab4d8d986ccd4d63668d99b06cb358d669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x771c3719ad60d6cd346ccd360e9b5876366835ad19a6cb1acd8d9359a0d6b19a6cb1acd8d9359a1ab5a0d66c6cc6b361acd8d9a1acd63669b06b358d66c36a0dd1ce1ce1acd8d9a39a6b06b363668e69b0d66c6cd81cd36366c366c6cc366c6cc6ac0d5ad1c726d4b1acd8d9b0da8da93569b1b20
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b9b1cd839b1ce1b5a0e71c6cd36686cd366360f8c73366686b58d66c0dad19a6cb1b34d4d8d93666836b4669b2c6cb4d8d9366686b5a0d99a6b1b31b34d86cd358d9a1cb353669ac1acd63669b0da0e761d35878dc1b34d6366c366c6b06cd363668d9b1ac359b1acd81b36358d9b0d66c6cd0d66c6cd1acd40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6bd1bb8c1cf039bcc1b86b9b1b839c786b5a0f19b34d91b34d360e9ad58758d9a03719d35b3343ac6b360dd874d81cdac3b1ad0dd1b835a6c6cc6b361acd8d9a03cc6b761d361cdc06e6e1e0e7871cd358d9b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrlrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrlrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrll pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ab5a38e4ea58e59ac6b34d61b51b589ad3668d8d90eb0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x752cd3966b1acd358746d49ab66c3390
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e718f19b36366835b34e61cd34d5839b587635a0d9b1b361ad351ad35386acd8d987334d8d9a3666c0d9b1cd1ad351acd386acd8d986b363668d66c1cb358d669ac0d66c6cd1acd86d3636686b34d9a3669b06b34d98d9a6c35a6cd80
  decide +kernel
