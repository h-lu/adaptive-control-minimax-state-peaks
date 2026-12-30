module

public import PeakReview.Proofs.BoxHigh.Part025

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7996 leaves, numbered 202173 through 210168 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ab4da59cb0e3935ad168e71c726da2c73368d6d139a73871b21b586ad689b2cd4d66b46726d4b0e3690
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6cde61e635ada07a3771b803c6ecf01cde606cd8da4da6c6723b361b38e1e38da8dad1039be381cf41e69ce0e71b86d0dc786b4d9a1ad366c383b8f078e35a6cd072d9b1cd839b1cd86d680771e0e71ad68399b34e6c1cd8e6c360f31ae69cd81e6c6e0e71e1ad36680dac59cb1ad39b0e364d5ad1680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e38ec6e1da3711bb83cf073380dd8770e661bb0ec6b681cb34dc5a6cb0379c1e635b4e681e8de71b806cf0e364d5b45a399ada1b368c73639c3636a41b368db1369ce1c723b4d86cf0e1b8f0dad0d5ad10d672b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1d3cd8e780f3760de06e3c3726ac74cf1c80ddc781f1c399bc3b86c8dd874db0039cc7361ab5a1ad3668c6ce58f1b26ad0da36b11cde0dc3672c7393560da6ac74ce721b50e99d8d91bb0f3873381ad3966a1cad3659cb0e039c6e1ad366b06cd366c3873368d9d8d90d6b4359ab461e38e66c6cf1b20d9ce47c3a61ab5683761d3c1cddc06cb3535726d2c1ab3963c726e2d0da072cd36b459b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7635cddc780e6f203737439b81bc3c3e31ccdd9e07c6399ab681bc8e79601add1cf33073d03c6f306e1ad9a730e6c6c6c3666c6cc3b1ad1b3601cf3d0f03e3c1b8dc7346cd800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x733798798d7a3799b80e6f8e007a379e86e00f46ef43c0737c606cdd874dc1cdd700e6ec1cde606acd963c6c9ce339039be381bd075b0d718e786c6d48f38733687335a734369cd1c079c399c399b61ada23b1adb41e69b836786c0d5a6d2ce580f37983781bc3c3b87331ada36c474ed0ed361b3c3806e3c3b1ada7341e6c6e0dc786d681bb8f03e31ccd9a6cd80376781f1c399acd681bcc3a6e6c73806d370e39356b45a3c71ad686ad689b34e6c3636a400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f1c399bb8f03e38733678e46f0e980de61d373760e6f3000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x79668
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e3935c5a3ae1b8c73363690d5ad0d66b346369672c6d39a38e4dad161b46d48f31ada1b69cc369b1c1bb360ee3c1e38dad01b2ce58d9cc6726d4b06d2ce58d9e1c726ada2d0da86e3c36b0d6b44d9a6cd86c6c8e66cd39b06cd39b0d873639b0d5ad0d69b347035a72cd43569b4b3961c0d69b2ce5839669b58b365870d69b2ce5871c9ad68b46b3668ce4dac58d9ac734e686d46d626ad359b0e36436b4356b44e59a9ab4cd3561b1b486b5a1acd5a30
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6d62cd963569b2ce5871b26ad5a3390da8dad13566d4b39619c8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrllrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlll pass_llllrrrrrrllrlrlrrlrlrrrrlrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1aadad1672c2e4e94e59a6b62d365871b49ad39668ce46cf0d8da4d69b3471c8e66b39a1b4e68e1cd8e6c36a35ad10d5ab435a72cd18dad166cb1b34d9b0e364d672b46721b51b5886ad686b4e59a31b58b394d5a6d4b3961c6c9ab568b43a36b10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ab568ce4da9636a59cb1ad3659a8e3935ad1686d1b526b4d966b0e390
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1add1ceb073d039bb06e1ad8d93599a3a6b1b340dc676358d9b0dc6c1d3639b0dc6c359ac6b3603e31adc6c73606e6c6e0e71e1b34d40e671b26b33474d636686ad686b3568c6b358d66c368dac473636366c359b1b34359b1b346d0d9a6a6b1acc0ec6c9acd474d8e6c1ad359a86b4d66b0e1b34d6359b0dac356b11b8d8e70d66c6cd0d66c6cd1ad0d9a6a6b1acd072cd36966ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6ee3c0f8e1ccde1d8d61e8e7600de473cdc3c039e86e1b3963c69b41b4d8d9e390dac1b8ec6e23761e4d703569b2ce5839669b2cd961c1e336763646ec3a6c0de1d8d478dc1ab4d59ac0f46e1cf06b34d639a6b07353668e6c6c356ad00f1c6cd8d9e3506ce68f1b0d5ad07a39e0e6ec0d966a73936583672c78e4d5a1b506bc6e1cdc0e6f06f06ce58e69ac0e71c74d4d9a39c6c1d34e68dc6c35a6b3406b5a2d3658e59a6d3586c6d26b4d668ce40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllrll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cdd8378369b2c76364d71c83c726ac74cf1b21ad683b1ae1d6c35c61bae0f38738da072cd36c59b2c1b2ce58e719c9b4b0d83c71d3c3b61ae23770798e66c06ec3b87330de61d3b40e59a9b2d369606f30e9ada7303c6ec0e71b1b26b4e638e46b668d9a70d669a835b46d89b4e38d91d98d670d69ac1ad396680dac59b2c72b4d9672c38d9359ab46720d5ad19a6d4b1b2ce58d71c9b4b0da36a4d69b2cd61c721b5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7c70e66cd8e6c0d9ce639b073639bc0d69b3503a79b1cf01e6ec1b8371e1cd356399e3900d9a6cd86c6d26b4d668ce473639b0d66b435a6cd1c366cb1e35359c86d46d68839b1cd86d46d626b4d9ac38d91ce370d69b360d9a6cd870e66d1b3b1b21ab5a1acd5a306b4e59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cdd0f0f33706ce361ccd66a35a69c1d35ab0ec6cc0f8c7336c1b69a39a67073ac3b1ac1b4b3963599a6b40e75874d6878dc1acd8d9359a359b1ac1b36366359a366c6b0d69acd80d6e8e6c39b07a370e70d669ac6cd81ce38e69b1b3439a6c6cd1b34d40e59a9ab2d3586c6d26b4d668e391acd358d66c359ac35a6cd1c3669a9b1b20d6c59b2c6cd3536686d46d689acd359b0e3646cd8d6366c3569b34359a6cd1c3669a9ac6b306b4e59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x78d8e6ec0e59a6cd960d9a9ce4d961b0ec6c9cce391e635c35b46b486b35686b4e59a8e0e7a1b878d93999c8e9ac74d41d8d4f1c8de1d35835a72cd073b0ec6b0f1b83659ac6cd35835969ac6cd3586d603966a6ad68b4da960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7c70e66e3b1a8f46f00d6ec3a76c0e6f301cde7039ba0d71c9ae2d1d70dc6399b1b480e9e6ee073c079e1c3c674d6c3b1b30dc73600d9e3646ec3b1ac1ad396686b4d9672c3873339369635b46d89b38e36436b4356b447a39da0e6ec0d969b2c763693599a0f1c9b8b1d8d9359a86d683b31cce1ad3661ce39b072cd359ac1b2cd4d9a6b0d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrllrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrlll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrllr
