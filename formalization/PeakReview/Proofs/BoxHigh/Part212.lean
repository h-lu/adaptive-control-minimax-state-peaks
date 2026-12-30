module

public import PeakReview.Proofs.BoxHigh.Part211

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7820 leaves, numbered 1641631 through 1649450 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrlllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e3c3e3c1ad9b46cf1b20778770e647b83ce1e03d1bb41cdd9c06cb394d5c9b68b01e637b0ee1c3e61d3b600df30e9da7340e73cd8e7006fc703e83b46b626cf0e3691da7360f1e1c3c786d686b4d9a200
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.r.l pass_llllrrrrrrllrrrlrllrrlllrrlrll pass_llllrrrrrrllrrrlrllrrlllrrlrlr

theorem pass_llllrrrrrrllrrrlrllrrlllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x77e3c07f1c03c7879c783c71ab5a0e66cd366c1b3639cc383e3c1ad9a6cd81b66e47c3b183c6c73781acd966a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrrlllrrlrl pass_llllrrrrrrllrrrlrllrrlllrrlrr

theorem pass_llllrrrrrrllrrrlrllrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrrlllrrll pass_llllrrrrrrllrrrlrllrrlllrrlr

theorem pass_llllrrrrrrllrrrlrllrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7d83ec0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrlllrrl pass_llllrrrrrrllrrrlrllrrlllrrr

theorem pass_llllrrrrrrllrrrlrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r pass_llllrrrrrrllrrrlrllrrlllrl pass_llllrrrrrrllrrrlrllrrlllrr

theorem pass_llllrrrrrrllrrrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l pass_llllrrrrrrllrrrlrllrrllll pass_llllrrrrrrllrrrlrllrrlllr

theorem pass_llllrrrrrrllrrrlrllrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d52adac59ca72cd4e65c9b4b0cd93572b45a175276a5928
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6d2cd35a6d4b3945c9b58b0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1dc7839c6cd8d9e3640e66f0ec6e23770798d701ec3a7839bae039669b2d369603cc6b7876347a376807d1d3ad81cddc78039bce06f41d8da4d9e19c8ecd8738e1ce36a356d100d9ca734d871b526b4d96728b91d33c6c8dd8770e660d5cad0d5a6cb394639c5c9b62c6b68d6d139a73871b21b51ad6883673478e986b5a1ad366a26cd963c6c9ce2e43636a4737839bb0356729ce4dc58369b2c76364d6721b43b87331ada36d11e63b43b4e686cf0e06b4e59a1cad35b166cb0e06b395a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x73771e039be380e66b4d9a1cd39b0e1cd8e6c36b0d5ad11e6c7360e6c6e1ad68378786cd369ab06cd8d9b90d80f363706e3c36b078e35a6cd83669b361c1f1e0e66cd366c0d9b368e78c1cd8e6c356ad01b2cd4d69b345c9b52c0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrllrllrlllrll pass_llllrrrrrrllrrrlrllrrllrllrlllrlr

theorem pass_llllrrrrrrllrrrlrllrrllrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1bb3c0f8e1ccd5ad03e61d3cd8e6c0366c5c9b52c78f0d8dad135a73619c83c671b49b4e68ce4756d0da738639c6e1b51ad6886d6835b34e6c1cd8e70da1cd8de0d66cd0d69b361c1e6c6e0dc786b4d9a0f1e1b4d58e673906cdc8d9d8d436b4072cd356b459b4b06d68b3963669b361c6c9ab95a2d0e0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.l.r pass_llllrrrrrrllrrrlrllrrllrllrlllrl pass_llllrrrrrrllrrrlrllrrllrllrlllrr

theorem pass_llllrrrrrrllrrrlrllrrllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.l pass_llllrrrrrrllrrrlrllrrllrllrllll pass_llllrrrrrrllrrrlrllrrllrllrlllr

theorem pass_llllrrrrrrllrrrlrllrrllrllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e3c369ab1e33720d9b91b8ec6a1b583761dc39987ce0f31db01cad37166cb06cb39635c726b62d0e0e66e3b46e2377079e0d9c07b0ec783c6eb6039669b2d369607a3769b80e6f8f00e71c6d26d39a2e46b56d0da7344e6c6e1b1b5a20eda1b389e3c38da91d9e0f1c6c399acd9a1b4e6c306ae5680d966a6b4d966a2e4da960d5cad169b52c6cd963c6c9ce2e438da9395a6d8b39619c870
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1d3cd39b03cd8e706e3c35a6cd40de71bc077a1e0f1c6cd8d9e364035a73619c9ad68b1cd8e6c36a356b44d9ca7393561c6d20e71b86d46ad689b34d9b0e36478e35a6cd83669b361c367347c3a61ad686b4d9a886ad5a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrllrllrllrlll pass_llllrrrrrrllrrrlrllrrllrllrllrllr

theorem pass_llllrrrrrrllrrrlrllrrllrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7670e71c399d686b39a23e386b56d07669cd839b1ce1b0356d4b3943696729b4e68b936b45870e673617527529ce378356cd0d69b3618e66c6cf1b21d46ad5a21c796688
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrrllrllrllrll pass_llllrrrrrrllrrrlrllrrllrllrllrlr

theorem pass_llllrrrrrrllrrrlrllrrllrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x798d6f8e0f386b66c73603d874f3639bc0037cc3a7d1bb41cde7800e6f3e60dc01cdf1e037cc0f3a639bc07370dec0d69b396073e60dc39c9b8b1d8dc4e671b483b1a9b8e474f0ed86ce21ab5681e6ee06f980f1e1e364e65a3b1a9d8db103c71e70d70eb686d3623a75b41e6c6e0dc786d406eb83b3c1ccd8379c1e635ad39a03696729b3c339356b45800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x77a1e0f1c74eda0ed39b06e3c383799b81dc783c71acd9a00e66f363703b8f078e356cd037c781f1c35b3c6c8f8763007cc3a79b1cd80e6f3e0de00f1e1ab5a1ad3668c6cd39e30e8dad11ccd9b1b36839b1cd86d43c6c737606b4d59ca1b353726cb0e00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrrllrllrllrrl pass_llllrrrrrrllrrrlrllrrllrllrllrrr

theorem pass_llllrrrrrrllrrrlrllrrllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrllrllrllrl pass_llllrrrrrrllrrrlrllrrllrllrllrr

theorem pass_llllrrrrrrllrrrlrllrrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrllrllrlll pass_llllrrrrrrllrrrlrllrrllrllrllr

theorem pass_llllrrrrrrllrrrlrllrrllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e6f073d80de8786ce58f1b26ae40f1c76364d71b48e9e1d6c367106f0ed87388dd7079c35b03569b4b3940f8f0733a71da3711bb43b38733806cdd6c1dc783c66d41be383cc6b5a73600f9874ed39a073771e01cf0ce4d5b458d6d61ada2734e70e36a40359a6d365871b26ae568b478d9399723b86b1da35b10dad0d672cd136c59cb1ccf0e364d5ad16871b520
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7379f30780df8e0366cdc8dc763641e3b18f46f0359cb341e8dda0e6f3c03659cb1ae364d6c5a0f1c9b8b4770e71399c6d21b507d874f07375b00e6ee06f981b4da58f1b89cf0ce40df307875b436713c7871b588ecf078e36873359b3439a7361c079c35b0eb686d39c30e9da7341e6c6e0f1e1b50395a6b68b39600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrrllrllrlrl pass_llllrrrrrrllrrrlrllrrllrllrlrr

theorem pass_llllrrrrrrllrrrlrllrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrrllrllrll pass_llllrrrrrrllrrrlrllrrllrllrlr

theorem pass_llllrrrrrrllrrrlrllrrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x799cd839b1cde0750e6c6e1d46ae69a23cde0e7cc06f43c3c6c9b8b479c399c35d1ada2078f0f1c9a9e63e60f46bc20de87a37846ee3c0f8e1ccd5b3406ad6e1749d4a0356abd1b626b8b42ea4ea50d5e364d9617527529d8d63d1b623768766c39e1c0d5cb350e59a6b8b4da5870d785c9d4a78e36b4359cd139a7361c6d486795a218
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7e3c0f8e1ad9a73680f9874f8d8e6ec00e66e1d46ad689b668b1e3c3669b360d9b1b3721c366e47c3b1c1d586acd59cb08399ad366c1b34e6c3873639b0ea356cd4479b47360e6c73c1ab5a0e7c1bd06ce539c9b8b06e4d963b1a9e390da81aadac59ca0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrrllrllrrl pass_llllrrrrrrllrrrlrllrrllrllrrr

theorem pass_llllrrrrrrllrrrlrllrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrllrllrl pass_llllrrrrrrllrrrlrllrrllrllrr

theorem pass_llllrrrrrrllrrrlrllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrllrlll pass_llllrrrrrrllrrrlrllrrllrllr

theorem pass_llllrrrrrrllrrrlrllrrllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1cabc71d46ada26b9a2d0baa4ea94d6b4e6c1cd8e6c3873639c3ad0d69b3511e6c7360e71bc1ab5a0de8786ce53c726cb41ccd8d9e36436a06ab6a59ca1b52ce535a6cd86726ad5a2c386e4d4ec66e42ea4f8a94e9e1db0e711bae0f3c1ccd81acda59ca1b2ce539c5c9b68b0e1e38e36b135736172366b3668734e6c31cd8e6c36a356b443a8d5cb3510cdb2cd442
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6ea55cd8e730ea356b44d5b93c5172175279528
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7cc3a79a736039bcddc0dec00f1e1d46ad9a26ad9a2d1ccd9a6f43d1bc20de1e347cc3a75cd01b785c9d4a0f878c7a375b01b71749d286e93a53ae6873c31cf0cecd1083cd3c6c1cd8dec0ee4e506e3e0ee4e50da69d33788479bb81cfc700f1e1d8dc4e66723ce1ae1d6d0da73440f1e1dc366359e688f31e69cd81e69cd8371bc1d406f33703b3c1e38ea0df1e07c70d6cd8e6c03cd159cd8dc38dad1356cd85c8072ad5c9d29da35b1367871d2175a27b34598a0
  decide +kernel
