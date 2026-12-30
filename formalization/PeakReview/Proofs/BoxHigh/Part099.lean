module

public import PeakReview.Proofs.BoxHigh.Part098

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7656 leaves, numbered 767563 through 775218 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b5a334da58d9a6cd86d1b49ad359a38e4356b4356b470e59a9ad68cd36961d46d48e731cdc1ad36686b4d9ac386d3658ec6c9ae390d6b435ad1873d0dc369b2c74d3c720e69ac6cf1c86b5a0e78770dc61bb83cc6cd81cb34dc5a6cb072cd636669b4b0da072cd635ad19a6d2c1b2ce58d5ad19c9b52c36a1cb34db169b2c368da4d69cb351c7239c6c6c9b4e68e391ada730da6c70d99b1b306b4e59a1ad3966a386d4b4d963669a9b3435ad0d6b460d69cb35835a72cd61c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x78e378770d986ec3a6da0378763587a376072cd6359c9b4b03d1d3b360737981ccda369369b1c723b361b38e1e335a8d6981ada3693671c723ce1cce1ad68d69835a72cd6035cde7039e073798370ec6c9cce364798d6c36c6cc06e33c9ad61b636686e8e9b03a6d61d8d9a1ba39c1acce4d58d669b3403966b1b334da586d46d49ad3966b0d8d91b68da4d9c71c8f31cce1ad63660d69cb35835a72cd61b0d6669ab1b334d9a1ab5a1ab5a380
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b8f0f31ae1adb0db186ee0f38738d80e9e1dc35c61bb83cc6cda072cd63719a6cb0376707c70e66b4e681bb0e9b9b1b806cf0d8d935a6cd1c72399ad39a1b4e68e1cd8e70dad0dac60738d8da4da73471c8d6d39a1b4d8e1ce3c36b0d6a60d69cb3580e66f30ec6b69cc0e6f301e8e766c0e6e8366d1b49b4d8e391d9c3671c399ac6b301cdd0f0dce386e38da872d58d59b074d6c3a6b03b8c78cd686b58d66873b0e9ac1ad4cd3658d9a6a6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1bb8e0f8c733798798d6d39a078ddc600dd1cdcf0f00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrllrl pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrlll pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b8f0f31ae6c73701ae6ec1bc0e7a1b8734d963a6a78e406ee3c0f8e1e38de1dc3661bb0e9b6800e9e6c6e0771e0dc71ccd8d9e3901be383cc733d1cf073760073637835a6cd60d69b361b0e69ab1b3c721ab5a1ab5a38371c73363678e41b363674d0d5ad06f0ec6b0f1bb03966b1acd36960e59ac78e4d961b500
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrll pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ce68e6e0d69b35835a6cd61b0e69b2c76364d9c721ab5a1ab5a3839ba1b8734d963a6a78e41cd3563678e4356b41d3c3ae1ae30ddc1e6399b40e59ac6b8cd36960e59ac6ccd36961b503659cb1ab5a38e4da960
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f1c399b3c723c6e0399bb0e9b60e6f38078dd839bcc0d669b2c76364e671c80e9ae6ec1cf4079ba1b8371e1e635c35b61b630ddc1d9c39c6d003678e46f0e9ac1ad396686b4d66b0e1b2cd963b1b26ce38e435ad0d6b461cdd839bcc0d5a6cb1d8d9399c720e69b2c76364d71c86b5a0f3873387336c36d1874d6d83ccdc1b3c36072cd4db19a6cb072cd636c669b2c3680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrrll pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e8ddc780e6f3035cd8e70736370d6b41ce3c3669b360d9a6cd86d0771c3c71b36366c0e66cf1a3c6e06ce639b835a6cd600f36370738f0d5ad06e38d9b1b360d9b1b361b50798e66cd8e6c0d73639b81cd8e7835a6cd601ab5a38e4da96366c7361b51b526b4d9ac363640
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrrl pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrl pass_llllrrrrrrllrlrrrrrllllllrrlrrllllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrrlllll pass_llllrrrrrrllrlrrrrrllllllrrlrrllllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cb34da59b2c3636935a72cd1c72369b86c6c9ab5a38e478e356b4359ad1c366c731b51b521ad359a1ad39668e1b52cd963566c6c9acd0dad0d6b460
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e38e766e0771e0f1c6b35a06f8c3a6b9b1cc0379c1f18e66b3681ba39e71c06cf0d8d9359ad1c72399acda1b368e1cd8e368d9037473ce381cf41ccd9b1cd8366c7361b5839b1c6b351acd360f331ccd61ad8d9a06b9b1ce0e6c6c6d43719ab46acd83cc6b61b63660da966cb1acd3536680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cde60de0eb86ce3878e36a36c4798d9b60d6d39b06d370d80f3873387336c36c474db60ecdc1b3c36072cd36c59b2c0f31ada73606b9b1b839c6e1acd681bb8f03e31e3366c6cd806d39b0d8d9356b471c8e71b86ad686b35a386cd8d9b0da8dac41b4dc36364d66b471c8f1c6b35a1acd68e1b3639b0dac36b10d69cb340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllllrl pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlllll pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x73d0dc3e387335a7341cce6c7360e6c7361ad681d37363703ce386e33669b3600ec6b69cd81b9b1b839c6e1ab5a06ee3c0f8c72d9b1cd01b4e68e3935ad19a39c6e1ad686b5a31b34d9a368da40e79c781f18d6cd8e6c06e8dd981cd8dc3669b360d9a6cd86d0e66c7361ad3646b4d4e0d6cd8e68736398d58733358d9a06e3366a6cd8366c6cd86d4366c731ad351ad35383734d1cccd586cd8d9a0da59cb1ab38e4d6680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7a3a79a6e039be380e66da1ada31cd39c363691e69b836786d0dc71ad36686b4d9a380d6b61ad8c6cf0da36a47670f1c6d0e66b4e686d39b0e06b34da59cb03b8f06e38d69b341e38d9b1b39a0d9b1cd86b5a0798e673639b035cd8e781cdc370d9a6d35806b4d9a38e4d6b4668d9b1cd86d686b5a31acd366b0d8da41ad3668e3935ad19a39b1cd86b5a1ab5a31b358e69b0da36a435a6b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlllrll pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x798d73771c0e6f300d737983781cf4370f8e1ccd69cd81cce6c7360e6c7361ab5a074dcd8dc0f3c3c1b8e366b1b36003771e07c635be30e9ae6c6c0f1ba00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlllrl pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllll pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1f1c399b3c68f1b0399e8e9d839bce01cdd839bb03566cb1d8d9399c7203a6e6ec1bc079e86e0dc787635c36d86d88ddc1e70e71b003678e46f0e9a86b4e59a1ad359a386cb3658ec6c9ae38e436b435ad1873760e6ec0d59cb1e364d99c8366cb1d8d935c721ad683b873386cda36c474db43b3706cf0d81acd369672c1cb34db166cb0d80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1cde60de0ee3c1b8e399cd1b8ec6c81e38dd879c399c1bcc3a6b5b00dd8798d707a375c06cb39635c726b63340798e67a3a7839bb8035cdd9c0e6f301cde60de0eb86b8c738da3691e6366d0d6d39a1b4dc3800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllrl pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlll pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrllr
