module

public import PeakReview.Proofs.BoxHigh.Part024

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7879 leaves, numbered 194294 through 202172 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x771e0f1c6f38dc0ee3c1e38d69b340df1c1e635cd8e6c00e5be383cc6b71d31cdc03d1bb8c07a3a79b8780e6e8399b3639cc1cd8e6c36b41cd8e78359a6cd60d9a9cd361b06e6c6e0e78786cd366c0e66cd8d9a1b3639a356803a6bd1bb8c1cf01e7870f19d35b34d0eb1b343761d3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1dc63c66f38f03e31cb99b1cd80dd1cf3300d6e8de660e781cdd0f0dcd8e61ce38d99a8733563566874d6c3a6b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x79be381cf40e7a1b8771e0f1c6b35a0e66cd8e6c1cd8e6c36a0f31ae6c73606e6c737039c6e1ad366b00371c798d9b398e6e035e8dd839e073760dc369b2c74d4d9a039e6e1e07c635b8d8e6c01d3cd8dc0ef43c1e33a67346e39a037c61d378d8dc039b1cde06b4d9ca1b34d9ac3878e4d5a3a673435ad0d5ab461b8e39a6b1ccd8399b46e361ab5a0dc6c7386b34d9a1acd8d9a3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cdf1839e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrllrl pass_llllrrrrrrllrlrlrrlrlrrrrlrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrlrlll pass_llllrrrrrrllrlrlrrlrlrrrrlrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6cb394d69acd19c9b52c3636a4d69cb3519c8d9b2c76364d6721b51b5a26ad369672c38d91d38ec6e23761e635c0d69b2ce50e59a6cb365870e671c9acb46d8d9359a1ad686ad5a21ace5686b4d966a31ab5a2d36963566a6b361b1b526b353390da8dad10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cde60dc3ad86b8c73363691e635b0db1b303ce1cce1ada35a474ec3b1ad072b4d966b039d61d8d686e8dc1ad38e4d58d669ad072ce364d668d9b1b34356b40d6e8e6c3c6c1ba39c39c359a6b1cd360738f0e69b1b3439a6c6cd1b34d40d69b2cd471c9b5a2c6b34d635a6c36b0d6b44d9a6a71b20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1d35cdd9c0e7a03cf0f06e33cc6b568758d6686e8e6c037c61d8dcd8db00de61d3b4e60737981ce38d9366d19c8d6b46d3931b3363641ada36c4d9b871c8ecc6cce1ad8d90d672cd079c70f19b0d6b1acd0e9b47360d966b1acd3583565a6ac6b34d61b506e33b1ad1b361b8e683a6d1cd86e3986acd6359b0371b1cd86cd3636686cd363668d69a80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrlll pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1f1c399b3c723c74c0d6ec3a7839bb8073760e6ec0d5a6cb1d8d93999c80e9b9bb073d01e7a1e0dc6798d70db1b237473600e67346e3b1b21ab5a1ace59a31b2ce58d71c9ae2c368da91e8e9e0e6ec0d96729b393658359cb1e364d9686d43b1b26b8d91d368e6c1ad359a1ab4d59ac380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x737983783cf60dc1b8f0e726ac74cf1b2078e3a7876c35c46ee0f38733603761dc399c1bb0e9da072cd4d969b4b01f1c399bc3b1b30f474ec035bb0e9d60e6e81cdd839c35b1b49ace391d8d98d9a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrll pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x74d3c72378770d90d672cd0d69cb351c37166cb1b36364d9b19c86d46d688dd874db07376701b2ce58d71b26b62d06ad36963b1b2738e390dac1d6c36718f1c6d46d623e38733686b5a72369cc703569b4b3960e59a6da2cd961c0d5a6d4b3960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x79bb06f03787878d93568e9c763640dc787635b0eb61b38e0dd9c1f1c399b501bb0f38738e0de61d8d6b680da59cb1ce38e4db4580f8e1ccdd879c399c1bcc3a76c01ccde61d8d6d39b01e3771c03d1bb3c0737906b6c35b44e69b871b23cd3706cf0d878cd5a8d69c98039c9b2c76364d71b21b5a1ab5a272cd4d6c5a6d2c363691d3c3ad86b8c375c1e70e66d039669b62cd960d96729ce33936961b0f1c6c6d49ad39a38e46b5a734369cc70e6c786d46b521acd5a1ad3966a380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6f30e9b9b1cde00e6ee3c03c71b36366c1b3639cc36a1ce98e6f035a6b350d5a6ce58706b9cc737039b1cf81ad3672c0e6ec1b86d3658ec6c9ae39078e4d5a3a67636435ad00d6cd8e6c1cd8e6c356b41cdc370d9a6d3560d9ac73361b41e71b8371e1b35399b03c71d339c8de1d8d906cf1b237874e0d69cb3406d68b3658d9a6cd5871b26ad5a3340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrlrll pass_llllrrrrrrllrlrlrrlrlrrrrlrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d36b683cd8dc1b8f0da83771c1e4d6ac0d6d166cb1cd370e3693566720d9b19c9b58b1e336a35a4e5a71b21b583c66b4d91ad39387334d8d91d6359a359b072b4d59ac1cb353569ac383d1ba1ce1ad8d98d668e6c6b41b6366359b0e6c734359a6b36073639a366c359b1b34359b1b346ad40da9672c6b4d668e3936960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x769ce0d9e1c371e1ab5a1ad3668c3b8e1e3356b41ad9a7239b1a6c0e59a6b5a2cd960da59cb1ad39a33936586c366c7361b46d49ab38e46ccd8d98d6686ad5a1ad359a8c39d61d8d686e8dc1ab3364d668d66c6b072cd8d9359a366c6b0d66ad06cd8d9a39a6c359b1b34359b1b346c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e6f8c1cf037a1e1f1c399b50e66b4e6c1cd39b0e0e9ada7381e71c3719ab00f19d373639c0f38e1e3365a0de61d3a06ee383a6b66683c6e839b1e1ad46b3526cb4d8d91ad8d9a359b00f31add874da1cdc0739b87360e71b87363668e69b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlllrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrllll pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1add874e1cdd80e6f0737606ace58f1c9b8b039bcc1b8768d939c71c8f3873386b6c35b10770d935b1b48e9da1d9b0d9c7035a72cd40f37983706e3c3b1b26b8d91d3c3ac6ccc078ce9d6c1e663666c1bb0e9b40dd9c1f18d6c1e8dd06b62d3658d6c6c9acd00e59a6acd961c6c9ab568b478d939c6723b87331ada3690d5ad0d672cd18da59cb1acce4d5a1b1b520
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6f30ec6b9bb381cde600f1bbc380f1c7633c6c8de1dc39981b8ec6c8dd874f035a6cb3941bcc3cc6b6d03d1bb3c037169b4b1ccd8da4da731c720d71c9ad8b475b0d7139c6c6d486b5a06cdd8798d6d07a376700e6eb81cde606b3936c58ed1ae2738e3640e6f306e1da730d9e1c3719b51ab523cc6b61b6366079c399b435acd1b4d383a6d61d8d683966a6acb4d600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrllrl pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlll pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b2ce58d71c9b62c3636a4d69b2cd471c8ed1ae2738e36479c399b0d9ab686ce68c1ad396686b4da59cb0e1acda33936a58e6c6e1b46d49ad366c38e436b0d6b44356ad0
  decide +kernel
