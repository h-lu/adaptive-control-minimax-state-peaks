module

public import PeakReview.Proofs.BoxHigh.Part022

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7802 leaves, numbered 178690 through 186491 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1aaf1e278b0ba93a94f31b37341adcd0d9b861d3cd8dc0ee3c1e38d9a6cd80752ae69cd8751b589b668b906ce6c3393a94dc786b5a1ab5a31b36366c38da90ea1b370cea4ea53c71b34dc7341b368f1b83cac1cd8e6e0eac355ce4d6843ca8d6ad9a8b93a9443a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x733669b39839b1cde07560e6c73781d61abc7272c235cde0e6f301cde60dc3c6e26e2e91e6366ae6c0d6b9b0734dc3a806f43c3c6c9b2e91d36b9b03adc1b3c3a80e9dcc1db0d9e186ee3c0f8c733669b8d8074ab99b8751ad9a26b668b900e55ab4d4eb8738e1ce38f34438f668b344f9a2cd160
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlllrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrllll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6ad7867527528ba4e94
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6f0f1e2379c1e635e680db8b939439669ccf3435cd84d7385d48639669ba359396867a9523d1bce381cf073357360e69cd8750e671c6d923ce3878cda69b3606b57239731c079b1b8371e1ab99b40f19acd9a1b363c6c3a83cc6b747361cd81b9b1e0e71c6cb6680db4d45a6a738da3c6c36b30d669acd86356c99c81d35b439cc3761cd835a69b33635839699b526b46b68d5c98d9a1d580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7c70e66ee0ec6ba0f46f3370035bb0e9e0e6e81cdd60e7835d1b626cb47663c66b6435c6b4c03a79ba1b81dc6399cf33c0ec6b83746ec00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrllll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1cde60dc3ce3706e3c369a9bc3c6e2078cd9a6e39a0de1cd1ba3706d5a6a07c635be30e9b5c83c6ec0378dc37073c3c39b31ad1d3639a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrlll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b3d874f3637a01cdf1e00e6f8e0737981b9b1cdd80e6ec1b86e4e53b1b3a1ae8d6c40de8786e4e53a7a1e8d71074e39c8dd9e079c399e680dad8b93940ee3c1e38e9e69b81dc783c71ab5a06f8e0f386cd9b1cd801ccddc781f1c399ab9b01bcc3a6e6c73c00de61d373639bc01cddc701e38d5b360d9a7361d439a7361d46d9a88d73639bc073639e835a6ce581cdd0f0dc9ca74d4e683c6a6b391b8e686d5a000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x78e39e878dc46f8e0f8e1ccd5cd00de7079c399d81e8e9e6c6f006e2e4e5399ab9a1cd39b0e8734e6c3a3b351037987635da073771e01b8b9394d6b9a1cd39c3a1cd370ea3b3441aec35ce135b85d48f38dc1b8f0d5b372078e356cdc8366c6f0e61e540f69a8b4d40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1e38e9d6e075b836787506f8e0f8e1ccd9b1e3600df1c1f1c399b34f1b01ec3a79bc1bd006cf0ea36cd136cd172399b363787341bc398e6eb80d5aba4e941e3639bb0356e4e50da6a770e670e5c7921c0379874d734e701e37c60738ea37344d7345c8d73639b073639e0d5b4d41ce38d5a8d96cd1c06b9a7360e6c73c1d60e6c6e1d61ab99b08f3c3c1b8cf1a9ad1bac39b01ad9b1e360dc6c7386ab69a03956e4d4e6c6d0e3cb344ea580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1cde0dc3578d9357483c69ac73d83b86f0c1e950e66c6ee0ee1ccc1e951ab9c6749d288
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6ee3c0f8f078e37878d91bcc3b1ad73600379874d78ddc780e7a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1bc6c6e0e7871b4d399b0399ab51b2e630e9adc6c7381b9639e1b0365b266d49ad1b339a38d5b26366839b1b46e3686cb591ad34d9a6c3a1ad4cd1cd8f0d699b4d0e6c6b1ce3686ad90d96c99b306ab99a6a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b39b0ba93a94e7871ad39a6c1cd368dc6d0ea86cb98cd6a43aa36ab669b0ba935136b4d168d6e3639c1cd8dc35a66d341b336a365b261f18d6cd8f1b036b47338e06ad933935365b319ad4c6b41cd8d639c6d0d5b235a66b4d1c3699a371b1ce1acb661b34d8d9b0d6a1ab64ce60dad341b34d8d99b1ac36a3596b4c60
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1bc6f306e0e7871e7870f19d358e68de1cd80d6cd39b078d8e70d96c83a6e6e1e07c6396cce680399d3ac39b0dd1ce06f8c3a6e0e6e839719ad4c6b46da396636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1e33a79b1cf01e6c783719ab6681be30e9b9b1ce00ddc781f18d6e39a3c6c07a377181ce370d5cd350da69bc39b21d0d9a6e361d1d69a235bc39a3d1b81ba39c39b8365c9a9b36635a0738f0d65b4c39a6c6e361b500f46ec1cf06b68d97263668eb1cce1acd81b9a6e0e71e1ab643666d30e9ad99cc1d8d660e9669ab93398d680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllrlrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1bbc3c0f8c6b761cd878dc03d1bb8c0e6ec1b87a35c4d65c8f31ad5c86cd66079c399d9a0d791ae623a6e6c6e0758e66b503a55b34e6c3a36c935a074d8e68dc738355ad34365a6a6b398d687506b9e670763587a3780dd1cf2c1cf41e3356c8d99cd1c3699a372d8738e35a86b3980e7878734d8e6c6c1cd635a371cd0d65ad300
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrlll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7c70e66ad9a0e66ae6c1cd39b0ea0ec6e6c737601e6c73c0de8786e4e53a6ba1ce403a959b368f1bc0f2a355e3c4f161357393585d4839a7361d1da6a26da6a2d1cdd8378372729dc399d0d9d1ae6883b86ce1ae3b11d3cd3703cd3706e3c3b3406d7345c9ca0ec6b878e46ecf03b1ae06d69726a1d8b34f19d91ab9b09ad2e4307a950e69cd8751b69a89b64b478cda69b8d839c6d1e361b5a68399cc6c6ad9307a951aad669b34d619d527288
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1de8783c7874f3639bc03cd8de06f0f0d6734dc80ddc781f1c3c66ebc0ee1ccea0de61cf2e000f19cf363703b8e1e33669b3603791cf363c01be30e9adc731cf00f1be30371e1ace66d06cda3761cd60f2a1b363c6c3aa355cd3611add1ce1cdc0f1bc1ce1acda4d68ec6b1b340dc71b33668734d8dc6c356c803cc6b791cf3743c073740739ba1cdc0e71e1f18e5cf0e6c3d1b80dcd8e70738f0d96d3039b9c781b9c371b34d9b000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrll pass_llllrrrrrrllrlrlrrlrlrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1aada59ca2e4d4d69b2cd46726d68b1ace59a2e4da9637166cb1cce364d9b1686d1b589ab4d966b0e390da8d6b44e59a6b5a2cd961c6c86d46ad689b2cd4d5ab45a6d4b0b90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6d62cd96395a6acd61c6c9ab5a2d0
  decide +kernel
