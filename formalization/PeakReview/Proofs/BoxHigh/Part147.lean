module

public import PeakReview.Proofs.BoxHigh.Part146

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7778 leaves, numbered 1138976 through 1146753 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7f81f9c03f0cde688f8f07573360756c8e6c736180f8cda3b1c7341f0f83a55ad334d603f9c0fce01f8f0799b1ccd81d96c8e6c736187c783ccd8e69ac0ecb6473639b0c07b1c7347638e683e1f06b4cd358d699a6b00e55e3c2d5b344d5a945d526a78f0d96c8e66c733618d5a99a3c786cb647336399b0c6ad4cd0ea8d65ac9726a6b2d64cd98d684d65ac9720
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b3723cf07b341ecd0e7842e55cf0bb93944ee4e5144e55cf0bb4d44ea514
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cab56cd167528b3a94d9b1d8cf1b885b95a26e2b94e785c9ab668b0b91e783c3ab66878f08f8f075a6c8765a8f19a0dcad0e7166d4a78e38da93565a13c786c6b4d49b2cb51b34d6359a1c72b4d668866ea5689ab6568b394d69ac6b345b526acb42e42
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ea54
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f1e0eb4d9a0ecd8e66c1e3c36ad03e3c1e66c6cd0766c6c8f1e1ab03a95a6b4d92e4d583c7866d689b34d9b0b91e3c356a366c6cd13669a99b21c3c786ad36473363668e1b36364d356478e3635663666c1d5a1ab52cd4d5a6b08f8e1d961d58d987638e6b06ccd35a35a6c1ccd3566359a359a6b0d5b21b33635a35a6c3669a8d66c6c983cad0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad366c2e4ead14e66c6cd871ab649b2d4b42ea4eb3453669a9a6a6b346b34d61b51ab4d6689acd364cd590
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1f9b1ce607e1d31e3983b35369ac07e398e6c0f3639b0766c6c80ff0f807f1e01d5ad0e69cd84e6c78d871ad36688ed36366873639b0da873639a3563669a980fe3c07f181da6c6cd83c731cd86ad439a73466cb648ecd351cd8e4d1cd34cd607e1e0f336366c0ecd8d9a1e3c365a83e387669a8756399a0da6c6cd16d49a9ab33535a03f36390f34d1d83d61d381f983e83ab1cd34d1accd61cd636681f60f83a6cc6b34734d60ec747358738e686cd358d6680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e6c7c3ada183f07e7806b4d9b4a0fe3c07f1e01b935b458f51b4e689cd8e6c2dad10770ced473c23e3c1dad07669b360f1e1c0da83ed39a0f3639b076a0f9b1cd81e6c7343b2c07f1e03f8e036da26d39b0b91d5a8e69cd139a699ab207f1e03ec0eb4d91cd8e6c3873639a36356475639663599b03e3c1d9a6cd07669a8f1c6ac1e63ab0e9b306ad4b353569ac0395a72b4d69b345c9b2c2e4dab450
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1fdb41da7360f07cd39b03cd8f1cc1d5b3400ff3639b03cd8e687669a83e69a1e58e803e1dc31ee0f8f076a06e5686ce536e273c2e4278dc4f1e16d48eb4d9a1e3c31e3c36ad0d9a6cd8438d5b5a2ce511f8f03e3e07669b3603f1e07c783b3636680da73459b568a7368e6c38d5a93669a9720ed6873c278f0e356cd11d9a6cd83c786d43c786ac6cd3521d43ccda366c1e3c356a1e3c3669a8d9b1b261d9a6a3c71b0e669b3072b4d59a86cd8d9a2da935658d599a9b3420
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7f340fcd8e7a300ed1573639b0b6a4d5b937161720f473c273c2eb44769cd83c7870f1f701ab5ca1b34f19b90870f9a1cf09cf0bb34479b1eb9a0eb9b07a80fb81fc7806adb689b4e6c2e40fb81fc7806af51cd39b09cd39a2ea41dc336e23e3e07669ccda07669ccd83c787540f52a07ca951d9a2aec66dc479e0f0ead9a1e3c21c72adc59b5289b8abc78751ad366c26cd399b0ba90bca908
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e3c38d5ae51366ca78dc4e785c85d48fc1f69cd01ab5b459d4a1b937163b473c278f0b6b44275b43c784f1e1d46b4d9a23cd8e6c1e3f036b41f703f8f00d729b935b4583c66e4770ced473c21c0da8da95a9b34d9b0b9356e2b9458438
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7c7e03ad366c0ecdc8ee19e369cd1078fb680dd2b40fdc0fe3c01f19b6d11e783c3b5a1cd39b081f8f076a1d69b360e6c73c61c1f1fa03b34d9b903e336d23b4e68676a369cd841ec3cf0783e781f1e0ead9a0356da2b9403f34e6c07e7a31eda0ed39b07801b4e6c2e4d5ad1639b1f0ee1871ab67289b937163c7389e3c2da90b6a4036a5729b8b394f1e16d49ad3668b0b9356e568ae5160
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b3723cf07a87b3439e10b95738b4eb45139573c2ee4e513b9394514
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1d5b9371455ea39c4f1e16d688eb4d9b078f0e1e3eda0372b43669e337210e355ab5a2cea5135a6cd85c9e9529d8cdb688ece707875b0e6c73610e395a6b9a2cda944e67385c9ad8b1ce3e1c3a35a6cdb4513d271d9c93b216e56885b52175217527d2ad9d385c9ad28a9528
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x73c2ee4d44ec94f87c1aad69a1cd935a39a6b43a86cb64cd5a90baad668b93513ad3453c786b34d46d363668d586cb5335661cd3934d598d6686ab59a1b2ccd4d68d669ac386b4d359a3356a42ead9a2cd44
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x72b4dc59b528b3ca94f1e16d689b394da9ad0b91e3c356b4369ac6d361369b1b3471ab521c6ada95a26ad68b394d596a6b42e42
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ea54
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7fc1f00ff0f00f1f606d686cd3c66e4278cdb23b1c7350e395a6cb3511f43e0da6b1cd3583b19cd1ce3686d439c73473361ab4d46b4d8d9a303e3c1d69b341d9b1d339a0f1f06d5a07e1e0f3368e66c0f336366c1e3c359a6c81d4ad355a9acd85c9b2c0fd0f81e99cd1ce3681e71b473360f8786b4d8d9a07c783b3636683b34d478e68d581b2d358d69ac2da935a6a5c8d669a9a6ac9acd07c3c355a9acd839a9ad1cd35870e69ac6cd86ac6b34d48f1b86cb46cd364d1b2d4cd60dab40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7e780fe3c037167529e3c2dad135a6cd85c83b19e3711e783c3ab5a1e3c21c3cf07ad07b239e11f1f603b34f19b903e33723b1c73507e0f83956acd40756cad16473c2e4ece514f1e1d46b4dc9b2c26d9365a3a6c9acd0b6ad108
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1cabc785ab66c26ad9b90bca90bca93e54a94
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllllr
