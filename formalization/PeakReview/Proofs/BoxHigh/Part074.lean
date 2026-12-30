module

public import PeakReview.Proofs.BoxHigh.Part073

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7760 leaves, numbered 572599 through 580358 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x770dc4e66c6c8f31ad86b66c369b1c0d69b2ce583569b4b3961b0d9cd1c726d62c6e3c36b0dad135a6cd86c6c86ad686b35a30dd9b0771e0f1c6d606f8e0f31ae69cd806cd8ce4da963c71b51b589ad39b0e3641b38e3935b45a399b686b68c734e70d8da4356b41ccd69cd83669cd86c39b1cd86ad686b3668e0d73639c1cd8dc359ad06f0f0d9ac73360d9b1b39a1b503966a6ad68cd36960d9672c6b4d9a38e4dac586d40e59a9ad68b4d960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ccd8d9366c71c8ecd86ce386e3c36a36b44359acd0d69cb3470dac59b2c6b4e6c38d9359ad19c86d61b5a23e387336c1ccd69cd839a7361b074d6d39b03cd8dc1b8f0d66b406d4b396369cd871c9ab5a2d06da2d3658e69b86c6d26b4d9a38e436b073639c356b4359ad18d9ac733686d46d62371e1b36366c1b363673436a1b3b1b23d1cf035a6cb3583569b3961c0d5a6d2ce5839669b58b36586c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e7a1b8371e1d8d6b683cd370738dc3683771e0771c3c71ad366803c71bce3703b8f078e366c6ce72037c70798d9e3a639bc006f8e0f31ccd9b1cd80f474f370dc0371e1ad36686b4d9b0e1b3636730dad0d6b461ccd9b1cd839b1cd86b5a0e6c737606b34d9b2c1b3539a6ac3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6bd1bb4d81cdf1c039bb381cf41ada369367871c8ece1ce387335b435b46039bcc1b8771e0f1c6d68399b34d9b06cd39b0d83cc6b9a73606b9b1cd839b1b86b4d9a01e6399ab6835cd8e6c1cd8e70da83a79b1b81dc78371e1ad366c035b4669b4b1cd39b0da36a4d69b3471c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrlrrl pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrlrl pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrll pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e38e66d1b3b1a8367391f0e986b35683761d3c1cddc06cb3963c726e2c1ab3963c726ccd0dac0d7a37839bb01cde0de83672c78e4d5a073d0f0ee1b26cd8d91d36c3ad86ce380ec6b1da3691bb0f38738e06ad3659cb00d5ad19c9b52c6ace58e726cb0da36a4d69cb351c720
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1bb8f03e38733761d8d61e8dda00f474f3798378039e8786cd963a6a7390734d8d9e390d6b41bc3b86e23761d35b039669b8b3960e59a9b334da586c1ccde1d8d91ec3a76037874d61cdd81cb34d5a6cb039bb381cde606b8d935b19c8eb8738c78e368da41d8d939c71c8f3873386b6d0d6c435a72cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrrl pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrl pass_llllrrrrrrllrlrlrrrrlrlrrllrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrllll pass_llllrrrrrrllrlrlrrrrlrlrrllrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x73cde60dc0ef43c1b8e3a6b9be381cf4079bcc1b8371e1e6366cd8e6c0d73639bb01cdc370d9a6cd580e9e71b81dc70f19d339a371cc006ee383c9ade473738f01cdd000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x798d6f30e9af46f073d8039bb8f0035e8ddc780e6f301cdf1c0e7a0f37983706f43c3b86cc6b68da474ed0ece1b38e01e38e9da73079c6e0dc786d681be383e38733669cd80376781f1c39c6ad681bcc3b1ae6c73601b4d8e3935ad19a3c71ad686ada31cd39b0d8da407c70e66f383cc6cd6d03d1d3cd3700399bcc3a6e6c6e039bb8e01cddc780e6f3035cd39b0736370da1ce370d69b3435a6cd1c1dc783c71ad36683c71b36367341b3639b0d6b4000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrrllrllrl pass_llllrrrrrrllrlrlrrrrlrlrrllrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlll pass_llllrrrrrrllrlrlrrrrlrlrrllrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1e6396f30e9b9bc1cf4039be300de37c60e7073d0f0f3d0f06e33b1ac6d351b8e6c06b71cd878d8371ce1ce1b34d6366c074de363703b8c78cd9a6a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x77a1e0f1e1d373639c0f363706e3c3669b3603771e07c70e66ce723c74c00f19bbc3c0ee3c1e38dd87670e71c1bcc3cc6b6d00379874d7a3767039e801be383cc6bd1bb41cde7003d1bcf43c03c71cce68dc763641b3c7237874d0d69cb341bb0f31ad83d1bae03659cb1b38e4d6c5a0d966cb1d8d939c71c86d60733761d3c1cdd6039bb0737981ab3963c6c9b339039bcc1b875b0d718e66c6c8ec6b61b4d6079c399c35b1b23a6d874d60d5a6cb35800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlrllllll pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x73798370
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlllll pass_llllrrrrrrllrlrlrrrrlrlrrllrlrllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6b9bb8f01cf40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlrllll pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e635e8e79bcc1b80e6f8e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlll pass_llllrrrrrrllrlrlrrrrlrlrrllrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ae6ee3c0737980e6f306f41e66e0dc786d0f1c6b4d9a1ad3668e0f8e1ccd69cd06cd9b1cd839b1cd86d68039e86e1f1e0f1c6cd8d9b40e66cec6a3d1bc078e639bc0d5a6ce580f31af1b1cde01e6ee073d039e86e1e39365a3b1a9d8da401e635cd8e6c0dcdc39e81cde0dc366a734d580dde1b81dc783c71b3c72378763580366c7361b586b5a26cd366cb0d8d91cd8de83669b3960d9a9b4d86c3b1a9b8e46f0ec6e21acd5a1ad39668e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1e38dd9c1dc70f19b581bcc3b1ae69cd80379c1e635ada07a3771e01b38e3935b45a35b686b68c734dc3636903d1cf363701cdf1c07335a7360e69cd86c39b1ce1b5a1acd9a30f363706e370d66b41b8f0d9ac6cda0d9b1b39c86d601e69ce0e71b86d4371e1ad36686b4d9b0e0ee3c1e38d69b36073366c739839b1cd86b5a0369672c6b4d9a38e4dad1680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrllll pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1bcc3a6e6f8e073d8039bb8f00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrlll pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7337c707c70e66f8e0f31ae69cd80f46f3c37001ec3a79be381cf400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrll pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x771e0f1c74f3783703bd0f06e38ec6b1da3691bb0f387338037c70798d9bcc3a75b039bb3c000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrl pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlrll pass_llllrrrrrrllrlrlrrrrlrlrrllrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f60f0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrrllrlrl pass_llllrrrrrrllrlrlrrrrlrlrrllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrrllrll pass_llllrrrrrrllrlrlrrrrlrlrrllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f1c3c71bce3703b8f078e3669b36037c61d8d73639b00399be383cc6bc6c737600f46f3d0dc01e8de6f06e039be380e66cd8e6c1ce639b0d5ad0737839e8359a9ce4d960d9cb1e34d686d41e6e1bd039e1e1b39639a6c0dc7876353c7237875c37181b3b1b23761e635c0d69b2cd400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x79be381cf40df3078799e0d9e1b0f1c6b35a1ad39a383cc7335a7341ae6c7360e6c6e1b5803c78798e66cd8e6c0d73639b073637835a6cd40de6c6e0771e0f1c73363678e401d3cd8e703ce3706e3c3669b3603771c1e6399b39a3c6c039b1cd86d46d626b4d9b0e3646e3c35a6cd83669b361b0d9b1b3a61ab5a1acd5a300
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrrlll pass_llllrrrrrrllrlrlrrrrlrlrrllrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7f1c0fa0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrrllrrll pass_llllrrrrrrllrlrlrrrrlrlrrllrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1df3d0dc07e700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrrllrrl pass_llllrrrrrrllrlrlrrrrlrlrrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrrllrl pass_llllrrrrrrllrlrlrrrrlrlrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrrlll pass_llllrrrrrrllrlrlrrrrlrlrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f983ec0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrrll pass_llllrrrrrrllrlrlrrrrlrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7ff1c0fa01b9f87c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrrl pass_llllrrrrrrllrlrlrrrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrl pass_llllrrrrrrllrlrlrrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrll pass_llllrrrrrrllrlrlrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlrl pass_llllrrrrrrllrlrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrll pass_llllrrrrrrllrlrlrrrrlr
