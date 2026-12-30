module

public import PeakReview.Proofs.BoxHigh.Part059

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7638 leaves, numbered 464944 through 472581 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d35cde0e7a03cdd83706f0f0ec6c9ad8d91cec3b38738e00ddc781f1c399bce0f31b36c0f46ecdc003d1bc1cdd81cb358e726cb06ce58f1c9b2c36a1d8d9399c723cc6b86d6c35b1835a72cd435a6cb3587073d0dc3b1b26b8e474f0eb61ae303b1a9d8d91bb0ee1cce06b4d966b0375c1d9c3c71b41bcc3b1ada73406b62d3658e71b1b49ad39a38e41ae3393696366d1b49b4dc38e435ad00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6f43c3ce1ccde1d8d61e37601af46ece0737980e6f381cf41d8d93671c723ce1cce1ccdb0db44074f37983703bd0dc1b8f0e9adb0769b836786c1bb3c0f8e1ccd66d000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlrl pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrll pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1bb0ec73383d1bb40e59ac6cce4da583659cb1ae3937161b50d6d1b49b3c38e4767839c70e66b686ada306b4e59ac1ad3659cb0e0e6f3073d0768d939c71c8f3873386b5b435b181dc371399b1b23b1ad8766c3671c0d69b2ce581e635ada0d734e70736370da83771e0771e0f1c6b4d9a035b4669b4b1cd370da36a4d69b3471c8366c71c9b52c6e3c36a36b135a7361c6c86ad680da59cb1ad3966a38e4d6b45a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x798d70ed86e2377079c399b039669b62cd960e59a9b8b4d961b43671b1b26b368e391ad9b43673470e6c6e1b51b5886b4d6686b4e59a383761d3b360737c701cce364d6d19c8dad86cd8e1b8f0da8dac41ad8da4d9b1c723b38738e1e38dac35b4435a72cd079c6e0dc786d60f1c6b4d9b06b4d9b0d83e387335a73606b9b1cd839b1ce1ab5a036a59cb1ad366c38d9356b466836b459b2c734e6c36364d66b471c86d680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x771c3c71bc3ae1b8c3761d35b40399bce0f31ad9cd03d1bb8f007a3a769b039be380e66c6d26d398e391da6c3671c371e1b5a1ad68c03cc6b9bb381cde601b9bcc1bd039e86e1f1c399ada0e66cd39b0734e6c360e9ae69ce079b1b8371e1ad366800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrrlrl pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrrll pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e8de7a1b80e6f30399b39a39b073639b835a6cd41cdd8370d9b2c76364d71c839a6cb1d353c721ad681e7a1b8371e1cd3563678e40f1c74f0ee1b88ddc1e635b01bc3b1b30f473b40e59a6cb4d9600d73639e0736370d9a6cd606e3c3c726ac6cec6c839a6d1b8ec6c86b35a0771c3c71b368dc74c0e66ec3a6b839bb01e8de0e6ec0d9672c78e4dc5806b4d9cb0e364d5ad19c8e69b1b3b1b21ab5a1acd68c6cb358d6726cb0da36a40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrrl pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrl pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrrlrlrl pass_llllrrrrrrllrlrlrrrrlllrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrrlrll pass_llllrrrrrrllrlrlrrrrlllrrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b5a2d3658e59a6b5a2d36586c6d26b4e59a3390
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e8de71e039bcc0d6b4e686d39b0e1cd8dc35ad0d5ad1879c78371e1ab5a0f19b34d9b06cd39b0da03cd39c1cd370d86e3c356b4359b34707c70f19acd9a0d6cd8e6c1cd8e70da81b2cd6359ad19c9b52c0f8e1e33669b3606b6731cd839b1cd86b4d9a074f363780f3c3706e3c366c6ce7201b34d9b0d8da4d66cd1c7239b1cd86b36686b4d9a386ce58e69cd0da8dac41b3639b0da8da935a6cd471c8e71b86b4d9a1ad366c3873363678d0d6b4356b460d69cb340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x74ecd83ce3c1b8f0da83f1c1e635ad39b00d6d19c9b4b1b8f0da8da935a73471c8366c71c9b58b1e336b0d6d18da7361b1b21ab5a0f19ad36686b4e6c3873639b0d6b435ad1879b1ce0e6c6e1ab5a0dc786cd366c1b34d9b0da072cd35ad169b2c1b2cd6356b46726d4b0da0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrrlrrlrl pass_llllrrrrrrllrlrlrrrrlllrrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrrlrrll pass_llllrrrrrrllrlrlrrrrlllrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6b9b1ce0e6c6e1ad366a0dc786cd58e99ce41cd363678e435ad03b8f078e366c6cf1a073378763647a39e03e1d387376072cd359b2c035a6cd1c726d62c6cd8d9ce436a36b44d5a6cb3961c6c835a6cd871b26ad68cd1b3639cc356b4356b46359a9cd36586d1b521ab5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6ee383cc73366c73603d1bce3700dc786b5a1ab5a31b34e6c363691ccd9a7360e6c7361b439b1b86b36686b4d9a380f1c6b36686b4e68e1cd8e6c36a36b11ae6c73839b1b86d60dc786b4d9b06cd366c3606b34da9672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrrlrrrlll pass_llllrrrrrrllrlrlrrrrlllrrrlrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7c70f19b5835ad39a1b4e6c383a769ce079c6e0dc786ad680da9672c6d39a38e4d6b45a0db45a6cb1cd370d8da4d66cd1c721b5839b1b86b5a1ab5a31b34d9b0d8da478e3669b360d9b1cd86d0e6c7361ad36686b4d9a8e06b4d9672c1cb34da9672c360
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrrlrrrll pass_llllrrrrrrllrlrlrrrrlllrrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7e8783c71e635ada0f34e70734dc360de6781f1c3c66b4d9a00e66f38f03b8e1e38d9b1b360379874d73639e007e383cc73366c73603d1bce3c0371e1acd686b4d9a386cd8e6c36a36b11ad9b1cd839b1cd86d60e6c6e1ad366b06cd366c3600f31af9874f3639c0737c70079bb8e073d80e6f306e1e71b8371e1b34d9b03c71b363673506ce68f1b0d66ad03cc6cd9cc73606b9bc1cdd80e6f06f06ce58f1c9ab000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrrrlrrrl pass_llllrrrrrrllrlrlrrrrlllrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrrrlrrl pass_llllrrrrrrllrlrlrrrrlllrrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrrlrl pass_llllrrrrrrllrlrlrrrrlllrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrrll pass_llllrrrrrrllrlrlrrrrlllrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6f1e0e786f8c3a6e698371cdb00f1e1b8e6d837874d81ce760dc7360db1b361b34d61b4d636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6bd1bb8e073c0e6f8c1b879ba1b8371e1d8d935c7239e1d8d903c674ed0eb1b383747381bb0e9ad83d1b83659b2c6b4d4d9a03c9add87361cdc06e787839c6736358d9b00371c74d6e8e70e780f3c386e339b1b1b36037987373301d37370f03e31cb66c73603746ecc0f1b86e1ad358d9a39b1ac1b4d63668e69b0d669acd81cd8d8d9b0d66c6cc366c6cc6ad06b66c734366c731b3350e666ac6acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlllrrrrlllll pass_llllrrrrrrllrlrlrrrrlllrrrrllllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6fc60dcf380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlllrrrrllll pass_llllrrrrrrllrlrlrrrrlllrrrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6f47373c3c078f1bc6e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrrrlll pass_llllrrrrrrllrlrlrrrrlllrrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x763f8e0f31ccde61d35cdc39e8078ddc7003d1cdcf43c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrrrll pass_llllrrrrrrllrlrlrrrrlllrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b6364d719c8eb86e3873368da435a6b3435a72cd1c369672c6d398e3935a99a1b586d688f31ada1b69b0d9c706ecc3a6b606d2ce58d99c726ccd06d2cd96399b1b26ccd0dac1ccd63598d9a68e9ac6cd0d5a6b360d669acd86c0
  decide +kernel
