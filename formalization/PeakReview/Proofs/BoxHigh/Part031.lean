module

public import PeakReview.Proofs.BoxHigh.Part030

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7527 leaves, numbered 241080 through 248606 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cddc780e6f3035ada1b4e631ce370da36b11e69b8371e1b50f1c6b4d9a1ad39b0e03b3c1ce38738d5ad0d673461f1c366ada0d734e6c1cd8dc36a072b4dad166cb03e38733669cd81ad9cc7360e6c73706b4d9a074f3639b03cdc3706e3c366ac7339a01ad366c38e4d5ad168d9b1cd86d686ad689b3539a6b0d8da9073639b0da36a4d69b35871c8e71b86b4d9a86b4d9b0e1ccd8d9cd0dac356ad10d5ab40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6ee0f386cda0f61d3b4e6037166cb1ce38d9366d1720e66726d8b1da36c4d9e1c6c86d60d6d39a1b4dc38738dc36b4356b4479c6e0dc786b5a0f1c6cd366c1b3639b0d81ab4da9672c1cb35356b45a6d4b0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrll pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x79b1bd0378786cd4e69b03c78763539c8de1d8dc41b3b1b23761e635c0d69cb340f8f0733678e46f0ec6a073377079c36707cc3a75b00f473b607379c06cb4da58db1b49b38ce4035a6ce5871c9ab5a2d1e34d68e99d8d90dad0d5cad13696729ce33936d161b1b520d9b1b3721b46d626ad3659cb0e391b8ec6a3d1bc0d69b2cd4359a6cd961c3c726b8b4770dc4e66c6d21b5a1ab56886ad5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrll pass_llllrrrrrrllrlrlrrlrlrrrrrllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1cb34d6b459b2c38d93572b45a3669b31c6c9b2d1acd358d9a1b5a1acd5a26b36359a3636a436b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6ad5a2d369636a59ac6ccd35871b526b4d9a3390
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ba39e71c0e6ec0f19cd36366c1b3639b0d6a1cd8e63563659a1e5a3999b0d9a6b0373639c1cd8f0d69b21e3365a36669b0798d6c369ac1ad352e4d9636669b340f31ad586d8d987636366c1acd358d9a3669ac1acd358d9a359a6b0d669b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1e33b1a9cd4738e68371d351b8e706b4d66a0dd1ce1ce1ad358d9b06cd358d9b0da8378d8e70738f0d9b1b3078cd9a6a3669a6c0d5ab45a6d4b1acd8d936364d99a0e59a6b35871b26ad62d1b363668d63569359a6a1b5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1d3cd8e6c0f370de81b8f0d9cb1e34d80dde1e07c635b39a3c6c0366c7361b51b5a26b4d9b2c38e473639e0d69b350d9a9b4d870e6a6d1b361b5a1acd68839c6e1ab5a1ad3668c6cd8d9cd0da8dad11e3366c6cda0d9b1ce61b50dc731ce1ab4d66c1acd4d9b0e06b4d966a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllll pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x76371399c6c8f31ae1d6d0da6c43572b435a6d2ce518d9b45a6d4b1b8f0d8dac4d69b361c721b51b5a239d6c1d9b83c71b506f8f03e31ad69cd01b68b396399b871b26ad68b41b38ce4dad16399b51ada2734e6c38d90da878e35a6cd0d69cd870e6c7361b586ad688dcd8e707363c36a1e3356365a6c0d5a6d4b350e59a9ab52d36587035a6cb350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b8b4da58d9b1b49b4e63390da36b44e569b5a2cd961c723b39a1b3c386e3c36a356b44771e0f1c6d60e66b4d9b0734e6c381ad369672872cd356d169b4b0e1b34d9b0e364d66cd17239b1ce1ab5a1ad36689b34d4d8d90dad0d5cad10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x79bce06f40dc7879c399b435ad39a1b4e6c383b1da7341e6c738371e1b5a00f19e6373639b03cd8e706e3c35a6cd80de71e07c635b34e406ee3c0f8c6b66c6cd80dd1cf38e039b1b86d61ab5a26cd366c38da478cd69b343669cd1c39b1c9ab1ab300
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1af9874eda0737678039bce073d81b8d935b168eb61ce278e36369039f306e1da6e0dc7870f1c6ad686b4d9a30f8f073359ad06cd9b1cd839b1cd86d407c70d6da0d734e6c1cd8dc360e9e69ce079b1b8371e1acd9a036a59ca6d39b0ce4d6b4580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrllrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1cce369369cd19c8eb686d3631b8f0da8dad10d6b4359cb344dac59cb1b34d9b0e364d5ab45a1c6d48f38dc1e3c36a1e38d69b360d9a7361c1f1c399ad39b035b3639b073639b0d5ad01b2ce535a6cd1726d62c1ad68b3658e69cd871b526b4d9a8ce43687398e6c35ad0d66cd13672c78d9399686c6d48e6f06f41b394e726cb06cd58e67390da1d8d4ed1b48dd87635835a72cd4395a6cb3587035a72cd4395a6d62ce58703572cd0e569b58b39618
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b8f0d9cb1e35368399b1b3c6c86d4378770dc46ee0f31ad81ab4d9672c1cb35365a6d2c38399b3b1b23761e70d9c06f0ec6a3d1bb40e569b2ce581e8e9d9b039be3c039c6726b68b1adb0d6c4e69b871b483b1b626cf0e391d9c39c70e66d61ab6886ad5a03659a9ad39668b936a58356b45a6d2c6ace539c9b8b0e36a4d69cb3519c86d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrrll pass_llllrrrrrrllrlrlrrlrlrrrrrllrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b8f0ee31cb66c6cd06d9a68e699ac1ceb0ec6cc0e9b9b1b0766399ab06e8e741b3639a36356935666a3669ac6cd037473686e39b06cd366359b0d66c6b06d8d98d66c366c6b0d9a6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x77870f19ccda371b40d6e39a39b078d8e70d66c6cd03a79b1b07718e5ab03726ac734d86d46b5a26b34d9a38d91b3639a359a8d9a6a70d59a6a0d9cd1e361acd5a1ad3668c6d363668da8d6a4738e3669a8d9a6a6c35669b306b4d966a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7a379b1b80e6f8c0e66cd366c1cd8e6c361cd8e6e0d66b435a6cd461b9b1cd839b1bc1ad3668371c6cd6366c1ccd8d9b0da80f3639c1b8f0d6b41b8f0d9a6cd8366c6cda1b0771e0f19b34d9b035b3639b073639c35a6cd01b52ce58d69b361c726ad62c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrllllrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrllllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrlllll pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1d3cde60de03cf0e1e33a6f1b1ce079c783c6734d8d9a06f8c3a6e5803798770d9cdd0e6e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrllll pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6e3c3e31ccdf1e07c70d9b368f1d301f30e79b87801ade473cdc3c073740e6f306e1af61d38737039ba1b86b358e69ac0dc6734d6366c1ce368d9b0d69b340f8c6b66c7341b9a68e666ac01cdcdd0f0378db81e3c39d61d8d9a1ce8e6c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrllr
