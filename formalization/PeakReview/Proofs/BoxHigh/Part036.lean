module

public import PeakReview.Proofs.BoxHigh.Part035

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7735 leaves, numbered 279040 through 286774 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7a3771839e0e5be383e31ad9cd1e3603d1bb8c07a39e6e1e039ba0e66cd8d9b06cd8e6c36a1e3639c35a6cd83669b361c1b9b1b839c786b4d9a0f19b34d46cd34d58073743c378d8dc1ce38d9a6cd073356c8d9731c1d35b2d0eb1b340f8c6b99b1cd81b9b1cc39c71ab073cb0e9ad0734d8d9a35a8d66a63566723969b1b31acd8079e1c3c674d6ac3b1b34374736035ba3a6c39b07a370e70d66c6cd1cd3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x78e3a7876c35c46eb83ce1ccd80dd879c399c1bcc3a76d01cb3537169b4b03798798d6d39b01e8de71e01cf0d8da4d69cd1c72399ace686d39a3873639c36b0d6b441b36c35b44e69b871b48ed3706cf0d878e356b435a6cd1c0d69cb340d9bcc3b1ada7340f1bb8e01cdd9e039ba0d6d1b49b4dc38e4769b0d9e1c3c66d46ad2073743c3cd8e706e3c36b078cd69a8d9a69b07935ab0ec6cc0f8c73359ad06b9a68e699b073ac3b1ad06ad68b4d96359a6a6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6f30f31af1bb8f01cde600f46ee380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1e3377a1e0771e0f1c6ecdc0ee3c1e38d66b40df1c1e635cd8e6c006f8c3a6f46ee3073c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x773169a8b34dc786d46d689ad366c3391ccd69cd839a7361c39b1cd86ad686b3668c1b96686b4d9672c31d4acd9ac73361d1b589aad9a2e433a90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ccdf1c1e635cd39b01e8e79b1b803d1bce3701cdf1c073356d0d9cd18e6c7386d1b588f3639c1b8dc36a1b8f0d69b3435a6cd8700e6f8e073d06b9b1cd839b1b86ad9a8371e1ab9a9b41b4d367343a83bc3c1e3366c6ce681adc7347360f1b1ce1acd36680771e0f1c6cd366c0e66ce72371cd06ce639b835a6b340f31ae731cd81e6c7839c71b3636680d69b361c726d68b46cda366c35ad0d5ab46359b1b346c6d480
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6e3c3c6a6e91bb360ecf078e3a80dd7075c39c741bce0f31ada734074ab67871b26ada2e40ddc1dc399d07b0e9e69b8072ae6751ab9b09ae6c2ea41cce8f344f3458dcd39b0736370dad06e3c36cd0d66cd860f52a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1cd8e6ec0d5ce4e50dc9ca7635d0d746d88743726a74f43d1b887477169a88dc78798d9d835d86b708e9e6c6e079c6e0f1e1ab66c01cf34dc0ecf078e36cd037c70798d9b3639b00d7361727529b8f0d5ad0d69b3463669b39a1d46d6881bb3c0f387337340de473cd8f00d6e17527529e3356cd83669e361d50e69cc71ad920f1c6d9a1b34e6c31cd39b0cea46bc6c737039b86e1b3539a6b03719b4d399a1cd36366c3a81b5b351727280
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6f3c3703b8f078e399b91bce0f38733a00df1c1e635bcc3a79b1cf00e6f8c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6f43c3e3873366c6f0ec681ccd9b1e8dc0f1b1cddc06ae727281d8d73760e6f300f379c0e7a06f4370ece1ce38733a35b44798d6d83b4e6c1ccdc36003a79b1cdd8079bc1bd03787878d9365c8e9c768dc406ee3c0f8f0738dd879c399c1bcc3b1ad6d001b398e6f0356b350d5a6ce5870dc9ca770d9399c6c87475a239bb06f06d3658ec6c9b38e41e393568e99d8d90d6b41d8d6c3ad86ce30dd9c1dc783c71b5039669ad8b4da58369672c738e3936d161b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4e59a33936b458d5ad169b4b1cd39b0d8da935a6cd1c721b51b5a272cd36b459b2c38d90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6f8f03e38733678d1e3980de61d3cdd839e8039c6e1ad366c1b34d9b0e1ccdc8dc76364356b4359cb3461e38d9b1b3c6a0d9cd1e361ab5683d1d3c1cddc06cb394d6726e2c1b3658f1b2733390da80e71b36366c1b3639b0da878d8e6f035a6cd435a6ce58706b9b1cdc0e6c6f06b4d9cb039e86e1ce4d963b1a9b8e41e35368dc7636435ad01b2ce58d69b346726d62c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6e3c3cc6b59cd06b9b1cd839b1b86d6073cd8dc0ee3c1e38d69b3600dd9b81dc783c71ab5a06f8e0f31b366c73601b4e68e3935ad16371e1b586ad689b34d9b0d8da40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1cdf1c0e7a0ed86b626cf0e3691d9e0e71b0e66ad686b4e68e03b38738e1ccda8db44798d6d836d39b0734dc381ab4da59cb03ce1b35a73606b9b1cd839b1ce1ad681d3cd8dc0f38dc1b8f0d9a9b3601ad3668ce4dac58e6c7361b51b5a26b4d9ac38d90734e6c38d9359ad19c8dc786ad686b3668c6cd8d9b4368dac4356b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f1c399b3639cc0d9bc3b1ac3c6ec0737839bb0356729ce4dc580ec79b8737601e6f381bd03787876364d9c6c8ec7875b0d9c600d9b1b39c86d46d689cb34d966cb0e3646f0ec68e6f035a6cb3960d669b4d961c3c6c9b38ce475c3998e66d1b621ad686b39668c0e731cd86ad5a1ad3668c6cd963c6c9ace436a36b11cde0dc3672c78e4d58369ab1d339c86d43a71da3711bb0f3873381ad3659ca1cb34dc59b2c381ad3659ca0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cddc780e6f3035b4e6c1cd370d8738dc356b435a6cd1879c6e0dc786b36683c71b36366d06cd8e730da80ee3c1e38dac1e38d69b360d9a7361b07c70d9b34e6c0d73639b073639c356b406d4b39635a6cd1c726b5a2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6f383e386cd5b40f61d3cd8e700d9c71c9b5a2c738dac35b44e69cd871b48399b1b49b4e68ce46d9b4369b1c371e1b51ad6886ad5a0d734e6c1cd8e70ea1cd8dc3b350d5b3611e6c6e0dc786b4d9b03c71ccd8d9e3641b372371d30d5ad01cab5a6cd19c9b58b06d68b394d9a6cd871b26b359a3390ea0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e635e8e769b80e6f8e00f3771e039bcc073798370ee37078f0d5ad078e3669b360d9b1cd86d07c70e66cd8e6c0d7398e6e073639f035a6ce500379f306e0778783c71d3cd8e780f3760dc1b8f0e726ac74cf1b203771e07c70e66f0ee1ccc3761d3b4000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllr
