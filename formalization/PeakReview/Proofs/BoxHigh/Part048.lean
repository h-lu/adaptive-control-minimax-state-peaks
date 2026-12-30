module

public import PeakReview.Proofs.BoxHigh.Part047

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7998 leaves, numbered 371766 through 379763 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x75b0d9c70f1c6d46d623e38733686b69cd0e69ce1c0d5a6d2ce5839669ada2d365870d69cd871c9ad68b4738dc35ad0d5ad13669b361b1b486b5a1ab5688
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrrrrrllrlllll pass_llllrrrrrrllrlrlrrlrrrrrllrllllr

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x79f306e0de87879c399b0d6ada1b39a30e9d6c1e66e0dc786d403c71d3cd39c0f38dc1b8f0d66b40ddc781f1c399b3639b006ee3c0f8e1ccd69cd80f9874f3639c039b1b86d1b526b4d9a38e478e35a6cd0d69cd870e6c7361b586b5a203e38733771e07c70e66b4e681f30e9e6c73801af9874f3639e01cddc78039bb8f01cde606b9b1cd839b1ce1b5a0e71b86b4d9ac1b35366c360f38dc1b8f0d9a6cd81e38e66d1b3b1a83678d1e361ab56800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.l pass_llllrrrrrrllrlrlrrlrrrrrllrllll pass_llllrrrrrrllrlrlrrlrrrrrllrlllr

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1e7cc1b8371e1f1c399ab6835cd39b073639c36a0e9e6c7381e71b8371e1ad366803c71d3cd8e6c0f3783781b8f0d9ac733680ddc781f1c399b3b1b23761d8f001bb8f03e3873366d1e3a60379874f37839bb0039c6e1ad36686b4d9b0e1ccd8d9e390da8d6b4478e366c6ce720d9b1ce61b5a0de1d31cdd81ab4d59cb06acd4da6cb0e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1af9874ed3981cddc78039bb3c073e606b68d6d139a6e1c6c8ecdc1b3c3878e356b4359cd180e7cc1b879b1b8371e1b5a0f1c6b4d9b06cd39b0d83e38733669cd81ae6c7360e6c7386ad6807c70e66b4e6835cd8e6c1cd8e70dac0e9e6c7381e71b8371e1ad366c0356b45a6d2c73639b0d8da935a6cd471c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrrrllrllrll pass_llllrrrrrrllrlrlrrlrrrrrllrllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1bdc780fcc0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrrrrrllrllrl pass_llllrrrrrrllrlrlrrlrrrrrllrllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrrrrrllrlll pass_llllrrrrrrllrlrlrrlrrrrrllrllr

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6f71e07c70e66ec3ce1cce0f9874ed801f30e9e6ecf01cf9800f9874fa377039f3006f71e01e38e9a9e391bc3b1b20dc763646ec3a781ad3659a83d874ec1cdd9c06e2ce58d71b26b62d06b3936963b46e2738e390dac0d7b0e9d839bae01cddc0e7cc0d5c9b4b1da364e71c72073e60dc3ad86ce31e38d8da479c399b435b4e686d39c380f3873386b5b435b11d3ad83ccf06e3c3681cb34db1672c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrrrllrll pass_llllrrrrrrllrlrlrrlrrrrrllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x78e3b1a9e391bc3ae1b8c0dc763646ec3cc6b81ad3659cb03770798d6d07a3766e01ae2d3658e66c6d26d398e3907338e4db163b61ad89b3c38d90d6b40d6ee0f31ada0f46ece01e8dd6c0e6f380e671c9b62c768d6c4d9c71b20737c7037a0ed361b370e1b8e36b0d6b447c70e66d6835ad39b0734e6c3603b3c1ce361ccd5b4369cd1c1e635b39a0f36370738f0da81cb35356d169b4b00d69cb346726d62c6e2d3658d6c6d26cd8ce436a35ad13569b52ce5871b20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7f43c0f8e1ccddb0767839c706f383cc6b5b400f9874fa3771e039bcc00e7b06e1ce4d963b1b26b8e41e364d9723a6b1da364356b41d35b0eb61b38c376707c70e66d40e59a6b62d36960da59cb1ce38e4d6d1686d078e3a7875b0d7186eb83ce1ccda03761e70e6707cc3a75b406cb39639c6726d8b03e61d3b4e6c073771e01ce3636a4d69cd19c8d6b39a1b4e6c38736370da8d6b441adb435b44e69b86c6d23cd3706e3c361e38d66b435a6cd1c0d69cb3500
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrrrrrllrrll pass_llllrrrrrrllrlrlrrlrrrrrllrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1af31ad9b1ce6079cc73780f1b1cf606ad3672c07cd8e7c03cf60dc1b8f0f1b26ad1d38ec6c803e6c7381df07d03f0786ce58f1a6d01fc3c0f8e1ccdc763646ec3cc6b801cd8e6c35ad0d5ad18d9a9ce4d961b1b5239e1bd06cd369ab06ce58f1a6d0da1d353c72378770d90d672cd0d69b2cd4700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrrrrrllrrl pass_llllrrrrrrllrlrlrrlrrrrrllrrr

theorem pass_llllrrrrrrllrlrlrrlrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrrrrrllrl pass_llllrrrrrrllrlrlrrlrrrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrrrrrlll pass_llllrrrrrrllrlrlrrlrrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6d2ce58da73871c9ad68b0e36a4d69b2cd46723c786d61ab5a26cd39b0e3691ccd9a6cd839b1cd86c39b1cd86ad686b4d9a8c1ab95a1ab4da96728c6b3668b936a58da6ac78ce721b46d626ad371672c38e436a35ad10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cdf1c0de83cd8e781b8f0d69b3581b8f0e726ac74cf1b20d9ce46e3b1b21ad681dc783c71ccda3678d90399bc3b87323761e63b407b0e9e0e6eb80d96729ace4db1600f8e1ccd9b1b3681b3678d47a3703c6c737606ad3672c076378d8e6f00f3760e7a06f43c3c726cb1d8d4f1b4806cd366c38da4d672cd1723678d1e3a61ab5686b4d9a8c6b3658f1b2738ce4368dac40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6be61d8f3639b01e379c6e00e6ee3c0737981ad69cd0e69cd870e6c6e1b586ad688f3639c1b8f0d6b41e3c3669b360d9b1b361b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrrrlrllllrll pass_llllrrrrrrllrlrlrrlrrrrrlrllllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e38e9d6d079a6e0dc786c1bb3c0f8e1ccd66cd00dd9c1f1c399ad681f30e9e69cd806cd8b936a58f1c6d1b589ad39b0e3903e61d3cd8e6c07377878078e356b435a6cd18d9b1cd86d1b588d6cd8e6c1cd8e6c36a1cd8e7835a6ce50d9a6cd8701ad9a7360e69cd86c39b1b86ad686b4d9a30f363706e3c359b341e38d9b1b360d9b1b3c61b5039669ad68b36580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrrrlrllllrl pass_llllrrrrrrllrlrlrrlrrrrrlrllllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrrrrrlrlllll pass_llllrrrrrrllrlrlrrlrrrrrlrllllr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6f8e0f8e1adc76351ec3a7803e61d3cdd7039bcc00e786e1ad366ac1b36399b0e1d33c6c8de1dc3990d5ab435a6cb39461e38f19b91b8ec6e20d9e3647b0ec706ae5683761e63b41e8dd9b01b2ce58e671c9ada2c1ab936c58ed1b89cf0e36436a0399b363678d07398e6c35ad078de0e6ee039669b4d960d9cb1e364d9686c1f1b1cdd80e6f06f41b353726cb037a1b878d939c6723ce1b31ada35b1076353b1b48dda1d9c39c70359cb3406d4b394d5a6ace586726b5a2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e3c3e31ad69cd079b1cd839b1b86d681d3cd8e703cd8de078f0d9a9b3600de71b81dc783c71ad366c06f8e0f31ad9b1cd80734e6c38da4d66cd168dc786ad686b4d9a26cd8d9b90d8dac40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrrrrrlrlllrlll pass_llllrrrrrrllrlrlrrlrrrrrlrlllrllr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1cdf1c0de83ada1b3626e3c3636a476783c71b50e66b4d9a1ad39b0e03b3c1cce1b356d0da73461e63b39a0f3639c1ce370da81cad36b459cb03cc6b9a736079b1cd839c6e1acd9a06f363703bc3c1e38d9b1b39c806b4d9b0ce4d6b458e6c7361b586ad689b35369ac38da41cd8e70da36b135a6cd871c8dc786b4d9a1b34d9b0e1b368d9d8c36b4356ad10d5ab40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrrrlrlllrll pass_llllrrrrrrllrlrlrrlrrrrrlrlllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7b8f03e38733771e07c78399b34d9b01bce0f31ae731cd800f987637a379bb06e039be3800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrrrlrlllrl pass_llllrrrrrrllrlrlrrlrrrrrlrlllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrlrrrrrlrllll pass_llllrrrrrrllrlrlrrlrrrrrlrlllr
