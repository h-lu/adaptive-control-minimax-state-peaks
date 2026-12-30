module

public import PeakReview.Proofs.BoxHigh.Part097

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7899 leaves, numbered 759664 through 767562 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x733761d37363701cdf1c03d1bb8f01cde606b69cd8369b86c39c6e1acd686b35a383b8f078e35a6cd073366c7360d9b1cd86d600e6f8c1cf07786e0dc786cd8d9b03c66cec6c8dd874d81b3b1b23d1ce0d69ab3580f31cb674c73701b9b87839e1e1cd358e66c01f1c3c71b36366c0e66ce68e6e07398e6e0d69b3580e9ae6c7381e71c3719cd36366c0366c6cd86d61b58c6b4d59ac3636473639e0d69b35835a6cd61b0e69ac6cd86b35a1acd68e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b8f0f31ad9b41ae6c6e0e71b86d606ee383e387335a73600e9ad9b079c78371c6d606f8e0f31ada73601b3638e4dac58dc71b586d8c6b4e6c363640ddc70798e66cd8e6c07a3a79e1b806e38d69b360d69b361b0d9b1cd86b35a1acd68e0d9cd8e6c1cd8e6c359ad07370dc366b1e34d58366b1ccd86d601e335a7360d69cd86c39b1cd86ad686ad68e0d736370736370d66b41b8f0d9ac6cd8366c6cd86d603659cb1acd68e3936b1980
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrlrlllrl pass_llllrrrrrrllrlrrrrrllllllrrlrlrlllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrlrllll pass_llllrrrrrrllrlrrrrrllllllrrlrlrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b9bc1cf40e6f06e1b39639a6c0de1e1d8d4d6c6c8dd876366074d3b1b23761d35835a6cb3580ee31e336763646e8e701add1ce1cf03c6e1ce1acd358e69b00d9cb1e393561b586d626b4d966b0d8d91d33b1b23761d360d69b2cd60d69b2cd61b0d669ac734d61acd686b35a380
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6e8e9e6e86e039ba0e66e8e9e0e6ec0737839bb035672c78e4d9607379839e0ec6c9ce38d91e6399b0d6b1ace03b1b2733636474d6c3ac6b381ad3659cb01e7a1e0dc78763536c6c8dd874d60399cec3a6b0f1b81bb0e9b0e6e0d99a6b1b34d600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrllll pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e38ddc781f1c399b3639b01bcc3a6b9bc1bc00de61e635cd8e6c07a3771e01e38d69b360d69cd86c366c7361acd686b35a3835cd8e6c1cd8e70d66cd073c370d9cb1cd360d9ac6cd86d600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrlll pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d37363703bd0dc1b8f0e69b1b3c72037c70798e66f0e9b0e6ec00e6c73c1ad366b06b4d9ac361cd356399e390d5ad0d66b4706e3c39a6c6cf1c8366c6cf1a86b35a0de1d8d987a376072cd6359a6d2c1cb358dc726cb0dac039c6e1ad366c1ad366c361b363678d0d66b4359ad1c1ce366c7398366c7361acd683c6e1cdd81acd63c726cb06cd63c726cb0dac06cb396359ad1c726d62c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x73798370ee3c1b8e359ad073366c7360d9b1cd86d6074d73639c0f363706e3c35a6cd803e3873359b41ae6c7360e6c7386d6074f38dc0ee3c1e38d69b3601acd68e3936b1639b1b86d61b589ad366c363640
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrlrl pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrll pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6f3d0dc0ee3c1e38ddc781f1c3c71b363673406f30ec6b9b873d000f987935e3771c0e7a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrl pass_llllrrrrrrllrlrrrrrllllllrrlrlrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrlrlll pass_llllrrrrrrllrlrrrrrllllllrrlrlrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e6399bb0e9e0e6ec035cde7039e81cde60dc3b86e31ccd8d91d35b0ecd86ce3803771e07c70f1c6ece0f31ccdb40f473ccdc003761d35c1cddc06cb39635c726e3341b2ce58f1c9b8cd0dad076c3718d9c6c6c8f31ccd86b66c366c70359a6cb3960d669b2ce586c1cf4370ee1b31ad8da474ed0ece1b38e03b1b31ada3691bb0f3873381acd369672c0dd9c1dc70f1c6d681bcc3a6b9a73806d3638e4dac668e66da1b68c734e6c363641b38e3936d19a366b686b631cd370d8d90d69acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f438f8e1e33761e6399c1e8ddb006cf474ed3701cde603d1bb3c073d06b6c36c636786c6c8ece1ce361ccd66d0d9b470074f37983703b8f06e3c3a6b66c1e71e0dc786d606f8e0f31ccd9a736000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrlrlrl pass_llllrrrrrrllrlrrrrrllllllrrlrlrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrlrll pass_llllrrrrrrllrlrrrrrllllllrrlrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b58cd3658d69b2ce586c6c9acd68e390
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x798d9c35b61b630dd7079c399b40e59ac6b8e3936960e59ac6b8e34da586d60d9e1b46d26b4e68e391ada734369cc70e6c6e1ad686b5a381ad39672c1ad3966b0d837474ed360737981ccda369369b86c6c8ecf06cf0d878e356d0d5b4701ada3693671b1b23b38738d873356d0d6d1c0d69b2ce581dc78371c6b5a0e66cd39b06cd39b0da0e9ae6c7381e71b8371e1ad366c035ad1c726d4b1cd8e6c36b0da935a6cd86c6c835ad1c726d2c734dc36a36a4d69b361b1b21acd680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrlrrlll pass_llllrrrrrrllrlrrrrrllllllrrlrlrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6f383cc7335a73603d1bb8f00d9c6d46d49ad39b0d8d91ada7360da7386c39c6e1ab5a1ab5a380e71b46d26d39b0d8d91ada6e0d9b86c371c6ad686ad68e06b4d9672c0d73639c1cd8dc35ad06e3c3669b360d9a6cd86d41f1c3c66cd8e6c0e66ce639b81cd8e6e0d69b35806b5a38e4da96366c6cd86d46d49ad366b0d8d906b5a38e4da96366c7361b51b589ad366b0d8d90d66b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7670e71c399ada1ada30e9ad6c1e66e0d9e1b40e59ac6b68e3936960e59ac6b638e4da586d60e69ce1b46d26b4d9a38e478e35a6cd0d69cd1c366c7361ad686b5a381ab967286b4e59cb0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrlrrlrll pass_llllrrrrrrllrlrrrrrllllllrrlrlrrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x79bcc1b837a1e1e6399c35ada1ad8c3a75b07670d9c6d00f1c74d734dc0ee3c1b8e35a6cd037c61e635cd8e6c01bccf03b8e1e38d69b340de61d35cd8dc0399b86d1b49ad3668e391ccd69cd0d69cd1c39b1ce1ad686b5a3803cc73379874d6d39c073771c01af46ee381cf40e6f8e06f41e71b839c786b5a0dc71b34d9b06cd39b0da83cc73366c73606b9b1cf039b1b86b4d9b000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrlrrlrl pass_llllrrrrrrllrlrrrrrllllllrrlrlrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrlrrll pass_llllrrrrrrllrlrrrrrllllllrrlrlrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x79cd1cde039cc6f81ad3672c0e7b07d0734d963b1b26b63641cd3658ec6a78e4359ad03bd0f078f0f1c9ab1b8ec6c81e38dd875c371c1bcc3a6b6c03761d8d9c1e8ddb01b2ce58e671c9b62c035a6ace586c6c9acd68e391e393563a71d8d90d66b3435a6b3470d9672c7338e4db161b586d68c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e8fd1bb073d00fe380e66cf1c8f61d3c073c723d1bc0d69ab39607a376839bcc0d99a6d2c76364e671c8359a6cb1d8d9399b1b21acd681e6ec1bd039bb06e1e393658e9ac763640dc78798d6c3ad86b638375c1f1c399b601d35b0eb86b8e0de70798d6d80d9672c6ce38e4db1600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlrlrrrl pass_llllrrrrrrllrlrrrrrllllllrrlrlrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrlrlrrl pass_llllrrrrrrllrlrrrrrllllllrrlrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrlrl pass_llllrrrrrrllrlrrrrrllllllrrlrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrll pass_llllrrrrrrllrlrrrrrllllllrrlrlr
