module

public import PeakReview.Proofs.BoxSmall.Part043

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7984 leaves, numbered 340830 through 348813 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b6399a6b47336399b03c39b3961c36c6acd9721e1cda3835a6a72d35a1b38e70d9c6c3671b386ce3c06d9ad35a06b639672e436d5a81ab356a371c726e38e436cd69ad0366b46db00d9c6c6b386b63b0d69c1ce33d11b35a6b435a7474e81cb39635a36ac6acd5a81cb93a71c8d366b4d474ba43599b4d681ad8ec3a760e9d874e834d726b91b3366359b30758ec3b1e039674b1ad1ab536669b2365b26b38e40e966c66b4d68d66c6cd83c5e21b3366cb1b39600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b3397272e478b3a583b360eb635a1d0d72e4f1723a59d2c1d987669b0e83ad31d1d27662e90
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ba74336366b4d686ce636730d9b31b36606e0dd3a19b1b56a36731b361b366366c0dc0e9d1d3a19b1ad35a399c9cce4359b386b36707670eb80dd3a3a74074e8e9d0cd8d69ad1cce4d9a1b35c39b0eb1d606e9d1d3a00f58ec3ad1e0cdd3a187c787899ba4c1d68eb40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x78f0f133cc798763b0639726c69ce398e71b0e71b8738dc0d69ad874ec1d3b0e9d00d6763b0ec760c6b4ce71c6c9b8e39c1ce33d180d5d8ec3b1d831b36339c6e1b8dc1b8dc371e074e8f43d1e806bb1e1e3c18d99b8e39c36c78748d603d47a1e8f40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b363699cc35b1ae60d69ad335b186b635b303d1e87a235c9ae46b3663666cc1d63ac3ac7580d6c71d89dc3a3b11d8b3a586b4d68d99c9b3343666c6ccd86ce3663671b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x763b0ec760cd8d9a6c9acd8d91e33c61cdd303a5e266c6ce58d8e6c0ec7856a6b38d9c35a71d383c58d9ad35a1d3a3a7406ad4e5c9cb19b35a6a3603ad875a1d68f40d726b91acd98d66cc1d98ecc3ac7580d69ad1b6c1b361b336c3b06ce58d68dab1b3560d6cd83666d3687606ccd6c63b0ecc7435ad31d987663a072d35a366726cce43666cc6ccd987338db1c399c6ce00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b363639b361c3666c7363835a7474e866c6acd5a8d59cb0d874ba4cd8d6c6b46c0d69b3361ad35b075b0eb60356a6b4d686b4d68ecc7980e71c6cc6ce361b3636366c366c6b81ccd8d6c35b1c366731d86b63b01b35a6b435a6b472e4e5c80d99c6ce1b38d9c1b336366c6c366c6cd81d35b0e743ad87a06ad4d69ad0d69ad1e63b01b38e3935b1c7383b1c72762e435ad351ad353969ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b8e67273391b8cf18dc6730370dcb4e5a399cc7336070db1cce4e6723719cc6e33981b87356a733636438366c6d5a9ad35a0e3cd870db35a6a1c6d6c3836b4d68ec6cd81c6d9b64386cd69ad1b363b038db3658701b56a6b4d681b3c71cc733987638e70ec71ce036b56a06ad4d5a8db361c6d8e1b638d9c1b36788e36d1c366c71b8e036cd69ad0371ccd8d9c39c71b8e06dab500
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7966c371e63b36a0e760eb1b66c1bc0ec6db272d906ec1d8db2cd9720dd803a6f1c789e2f1036b1b372366d87876386dad83b0ed8701b672cd80ecd86ce9b97386e701bce073738e4e7183d681cf30dd839ad61ec01cde2e4f17206d8dc9b1b66b0ec3cd136cc7476620db35a035a66ad9b1c9ce39c1a35b3635a0d6cd8c7660d738f0f47831e59b1ac1ad663b303d19e886bcc59d2c6b41aecc74749d2e91a3acc1ab5e2cc7669874e874eb30e9d068f4b3635835d2cd31d980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ba74336366ad686ce636730d66cc6b36606e0dd3a19b1b35a6b436731b3986b366359b303703a7459b1ad35a366c6cd8359b386b3670766c3b360374e8e9d01d3a3a7433635a6b46ce6399c86b3670d66ce0ecd8766c06e9d1d3a00f58eb0eb475a0cdd3a187ac75875a3ad066e9d0c1d68eb40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1acf1d878f063673c39e0e71ce072e4e5ce0da7637a3d01ad369ba5d206d39be18369b3762c00f866763b0ec760c738e719a371c738d86e38e71c1ad3667360d69b3360d69acd986b4d6cc00d9f0b1b3c78788e5c9cb91b4e6c369b360ed876c01acf1d878f06399a6e38dc7839c6e3c0da6b661d35b075ac3d003aeb475a1da3d061d7a3d0f44c1d68f40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b71c73b0f078e3761e03673398e6730e71cc78cf180ee4d86d5ad1b38e66c03674f383783cc6da9b5073b039d86ec1d36cde039e7006e399cc733986e33c63719e301bc5e3878be1c0dcb4e5a399b1cce600de38dc78396e3c06ce71e387638ec70738ec78369b1dc3c01d9c3738e39c6c371c738dc01b39d87b07378f0f80dd9c06e3d839d86f380366c6d8e3b870dd3a3a741c766d43836c6c766c3c1bd1ec0d8db5396c87803cbd1397886ce71cc7638e61d8e39c3b1c73800
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6f30f0e7726e41ec0f61c73b360f603599b8dd0da78367873c0d1af1672c6b41ae9d1d274b18eb306b9e1ce1ce3c18f2cd8d60d6b31d980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6d8e7e1839b1cd9e39c3c7803673a1b4e6f8603ad1d6875a3d0359b31ce366e1b39b0770ee0366d46ce636730f31d9807c33366397272e46ce6c369b4da0f361e6c06cd5a8d9cc6ce61d98ecc01ad3678ec3c781b363b1d61d8ec035a6e4e3b1e6c1d8ec0d5ad1b36366c1d63b383ac75801d68eb43ad1d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1adce1bc1a3738d6835ce33631d660d7331d9a1ad663b303d19e88
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad34d69a6ce364e71c6c8ec71c9d8e3b1075b1ad06b672c72cd83b306b33671c78e1ad8f0f1c1dc3a3a4ecc5d20ecd8d835cb39635a1d981ba59d2c6b43a8ecc4f4b363587476620
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6aeb475a1da3d0635a66b366c63b360d6cc760d78bc4c75a6b06b663cc0f467a20d7a3d0f44c6bb1d1d274ba46835a6ad6b1d69874e874eb30e9d06874d74b34c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6b6698ecc3a93a9d4748d3674c6c6e1b4d9cb0db606ccd8e6d1b681d2ec4cd8d9cb1b346d59ad303666c6cd36b406b4d74bc4c3a6b660eb661e80d69b1b6370dc35b1c399b68761adc3c0d6b4d61d87989d9cb18e8ecc40
  decide +kernel
