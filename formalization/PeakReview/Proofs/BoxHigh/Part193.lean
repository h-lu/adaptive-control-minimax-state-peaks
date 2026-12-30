module

public import PeakReview.Proofs.BoxHigh.Part192

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7923 leaves, numbered 1495809 through 1503731 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7c78399b3c6c8de1dc3640d6ee0f3c1cce0de61d3b01e8dd6c0e6ec0dc5a6d2c6b6364d99a03c9f61d3a1cdc079b86e0f19d358d9a399b00e726cb1d8cf1b486d46b5a26cb353665c9b2c38e473c3ac6c8dd1ce0d5a6acd43659a9acd35870d669b34734d86b586b4d9a20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1cdf1c0de0fc3b1c3d1bb4073760dec0d9ca78e4dc5a073e60dc3d1ae26b8b47670e670d71ac83ce1ae1ed0d9b11d3ad0eb1b341ab6966a079bb06f03c71d8e64d71b23a6d1cd80e5d368e6c371cc1bb0e9c39b0d5a6b1ad3600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l.r.l.l pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlrlll pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlrllr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6b7c707c70d6cda39d301f30e9e6f073760039bb8f01cdf1c06cd9a6cd839b1cd870e6c73706ad686b4d9ac30f398e6c1ce378359b341bd0f0d9b2c78d935720f19b46cf1b21b500
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlrll pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ce3a76d07cc367846ee3703b8f0738d69b3600df1c1e635ab9a07a3a79b1cd806cf0b93a94f1c6d61ab5a26cd8e6c38da903e61d3ae6c07379e1b8073c2ea4e94e66b366e41cd8e6c3aa1cd8e6f03aa3578dc4d961075cd839b1b8750dc6e1d46ad9a23cd8de81e3c366a6cd81e38e69a74e3d1b883678d91bb0f31e06b96680dab6728b93a940
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l.r pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlrl pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrll pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1cf3639f00f363781e38da6a733680dde1e07c635bb0e6c3c6e00d9a78e619dc9ca2769a8a73760e7a0d9749a9d8d66399a0ed87389b2e91d8d6c39ac1d50e69b46e368751aad9a6883c786d353b86a6e90733723761dc399c0f2a1b3723761d360f2a3956ba8d69365a11cce9da1d68e6706eb0e9b0379874ec1e3741ae2cd96359a9ad03c6e1bc1acd935a39b1ac1d8d98d668e6c6d0d56b3406b956cb3585c9d4a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6f43c3cd8dc1e3c356cd078e356cd0d9a7c3c61c1f1e0e66cd8d9e3640d6f0f1b23770798db01e8de0e6f303659ca6ae4da5803b1e6c736079b1cde0378786cd369b2c06f3637a03bd83c1e38f19ce474e3b46c806cd366c38e93acd458e731cd86b5686b4d9ca26e4dc58ec6e2733390e36b440
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrrlll pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrrllr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1cde0e6f380d57a35b84d785d483c6e26e2e479c35ab66835ae68734e6c307a950f1b26ae4798eb9a0ee6873370c1ea5472ae69b8676689d9a288
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrrll pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1bbd0f03e3c1ccdec1ec39c46f8f03e386cd66cd800fc70798df30f27d1d3d0737600f1bbc3800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.r pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrrl pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrl pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrrrlrllrlllrrrrlrllll pass_llllrrrrrrllrrrlrllrlllrrrrlrlllr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e63d0f46b708de6c73e01e6c6f03c786af19b40356ce6c2ea4ea50d6e17527529e3c3578d4da0e66c6f83e1b21d50d9b1be0f86a1d51ab65d274a21c35e17527529e38d5ccda0d9b1f0f18754366c7c3987546add272886756ae93a5169a88
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l pass_llllrrrrrrllrrrlrllrlllrrrrlrlll pass_llllrrrrrrllrrrlrllrlllrrrrlrllr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d8de8de6f8e06f600e6f8f003737787039cf3c01bd0db83cf9837078e3ce1ad9a78e6079a7360e6c6f07727281d3cdd7039bcc03cde0f078cec7331ace474eb0e6b001e33a79a73607970f19d41be30e9b65c80df1874db3639b01e37c60738f0ed343669ccda1365b345d48d7336371b06e398e6c355ad341cd3c36365b2601f1e0d9be30e9b7473873603c78de36c00d9b8e6da0dd8763734d01cdd839bcc0f3637078f0da69b341cf0d5a8e5b261b9b1cd0f1c6cb0e69ab1ab3000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7c70d6f8f03e3c1ccd5b340f98798fc398e6ebc000d6f8e0f386b57340f474f3639bb001cddc780e6f8e035ab9a1cd39b0e1cd39b0e3b93511f1b1cdde00e7b06e1b9394ebc1ce3a8733a8dcd1037a1e1b9394ee1b3a86ba373441d8e39e23799b81d9e0f19d603b9a2d3400
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrrlrllrlllrrrrlrlrl pass_llllrrrrrrllrrrlrllrlllrrrrlrlrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l pass_llllrrrrrrllrrrlrllrlllrrrrlrll pass_llllrrrrrrllrrrlrllrlllrrrrlrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e3c3b1e6c7378079b1ce0de1e1ab9a6c06f3d0f03e3c1b371b1b8da00df1c1f18d6f0e68f1b806ec3c6e787370073e0de8357a371365c83c6a6e474ee683b91b3887a543c66d1b8e6875472ad969a88f1c798d6ae439b30de58736606ee3c0ec6b683d1ceb40e69cc67649a9e336a365c98e6681e363c73835a69ad3439cc6b1cd98d686d900
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x77cc1e0f1e1e70db368f61d3d00f363c6f40737837cc0d5e8d784de175203a79bb8dc0737c70079be3c073d03c78771e0e71ab668399ab668734e6c30f8c6b787351e8dc07c6c73839e1e1b4d369a000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.r.l.l pass_llllrrrrrrllrrrlrllrlllrrrrlrrlll pass_llllrrrrrrllrrrlrllrlllrrrrlrrllr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e6f07379e00de87878f13c58f3c1ccecd06cecd0d9cd840f87878f13963ce1aecd06bcd0da7361074f43d1af08ddc781dc783c71ab66d00d5b39b0ba93a940
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.r.l pass_llllrrrrrrllrrrlrllrlllrrrrlrrll pass_llllrrrrrrllrrrlrllrlllrrrrlrrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6f9c0e6ec0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.r pass_llllrrrrrrllrrrlrllrlllrrrrlrrl pass_llllrrrrrrllrrrlrllrlllrrrrlrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r pass_llllrrrrrrllrrrlrllrlllrrrrlrl pass_llllrrrrrrllrrrlrllrlllrrrrlrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l pass_llllrrrrrrllrrrlrllrlllrrrrll pass_llllrrrrrrllrrrlrllrlllrrrrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cdd6e039be3c0399749d29d7360e6c738750e6c6e1d46ada6883ae6c1b8f0ea1cf0ea35b344771e0f1c6cd37a1e8dc40e66cd37878d906f0f1a3d1d3b9a036e2e4e9406d5b9351749ca0eb7073c3a1ce3a8db3447c78399b34de1e3640e66cd37878d41e398e6ec0daba4e501b573345d274a1b668b4d4f878c7376c06d9749d286d353b61b3c31cf0ceb109b4e53b8738c7333c90bd62b108
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r pass_llllrrrrrrllrrrlrllrlllrrrrl pass_llllrrrrrrllrrrlrllrlllrrrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r pass_llllrrrrrrllrrrlrllrlllrrrl pass_llllrrrrrrllrrrlrllrlllrrrr

theorem pass_llllrrrrrrllrrrlrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r pass_llllrrrrrrllrrrlrllrlllrrl pass_llllrrrrrrllrrrlrllrlllrrr

theorem pass_llllrrrrrrllrrrlrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r pass_llllrrrrrrllrrrlrllrlllrl pass_llllrrrrrrllrrrlrllrlllrr

theorem pass_llllrrrrrrllrrrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l pass_llllrrrrrrllrrrlrllrllll pass_llllrrrrrrllrrrlrllrlllr

theorem pass_llllrrrrrrllrrrlrllrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1e363669a3669a6a8d569ac359a6c355a6a6b1a8d59a6b1ac6c9acb0d6599a8
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b4d635a3669ac3596c8d9a69b318d68d9669ac6a355365a99a5ac98
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x770d9ccd0d9ac6b343b1b346ccd836669b1b31acd86b36358369a6c6b346b361acd8d61acd358d66c0d99b1b346cd361acd3661acd8d9a3658366c6cd1b34d86b363646b36364d961b2cd3583669ac6b361ab51b2d4c6b46acd358d60
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cf0de1d8dcd341bb0ec6cd039cf3078e6d81bc6d0f1c6cb0e66ac6acd0dac6cd1acd80dc736c1bc3a6c1cd6359a3666c3669ac6cd076366c3669ac369ac6cd0d66c6b46b4d80f1e1ba39ac39c6cd06e39b0dc734359b1ad1acd06e39a3668d9a6c6a3669b1a9b2c0d9cd8d91cd8e63561cd34d8d661ccd8d668d66c1ab3358d63669ac1b2cd366359a359b1ac35a5b21b34d359a33596c986b36358d668d66c6a359b1a9ab0d9666a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrllrllllrrl pass_llllrrrrrrllrrrlrllrllrllllrrr

theorem pass_llllrrrrrrllrrrlrllrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.l.r pass_llllrrrrrrllrrrlrllrllrllllrl pass_llllrrrrrrllrrrlrllrllrllllrr

theorem pass_llllrrrrrrllrrrlrllrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.l pass_llllrrrrrrllrrrlrllrllrlllll pass_llllrrrrrrllrrrlrllrllrllllr

theorem pass_llllrrrrrrllrrrlrllrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x738e7c706e6399ab07368d9a0f61d8d9ac1e8e686e3669a8e69a6ac359a6b0d669b03d1d35873361ad358d63646b4d6358d935960
  decide +kernel
