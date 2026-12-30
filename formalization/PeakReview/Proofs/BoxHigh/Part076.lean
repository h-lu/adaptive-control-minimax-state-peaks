module

public import PeakReview.Proofs.BoxHigh.Part075

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7831 leaves, numbered 588176 through 596006 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1fb07d80f87c1e36e36e036e39b81e3c3761d8e6d341cec3b1b3600ec6ce6e1cde01b39b873703787370736c369ac39b1b3400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrrllllrlll pass_llllrrrrrrllrlrlrrrrrllllrllr

theorem pass_llllrrrrrrllrlrlrrrrrllllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x73c3791cdce3c06f0ec6d9a039be306e39b981ae6c7360e6c6e1ad68371c6cd36686cd3668d8378d878e3669a873356356680dc73b06e39b606f1c39c6cd350f19ab1acd0e6b1b361b34d607636734d0d9ac6b3436c6cd86cd3583669a9ab1ab31acd1b33636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1e38e9e69ce079c6e0dc786b4d9a06ee3c0f8c73366c73600ddc781f1c399ad39b01bcc3a6e6c7380738dc36a36a4d69b3471c8f1c6b4d9a1ad39b0e1cd8e6c36b0d6b440de61d373639e01cde6078e366c6cd8366c7361b50e6c73706b4d9a86b4d9ac3835cd8e70736370d69b36078e366c6cd0d9b1cd1ad406b9b1cd839b1ce1ab5a0e6c6e1b34d9b06cd4d9b0d83ce3c1b8cd9a6cd81b366c734366c731acd40dac59cb1b34d9b0e364d5a9680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrrllllrlrllll pass_llllrrrrrrllrlrlrrrrrllllrlrlllr

theorem pass_llllrrrrrrllrlrlrrrrrllllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f8e0ec6cf46ee3c07374039dc1e70d9cde0e6ec00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrrllllrlrlll pass_llllrrrrrrllrlrlrrrrrllllrlrllr

theorem pass_llllrrrrrrllrlrlrrrrrllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x73e0e6dc781bc7839c6ee3c0f8c733678d1e36037473738f001cde3c0de37078f0dc78dcd06ec3b1cd800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrrllllrlrll pass_llllrrrrrrllrlrlrrrrrllllrlrlr

theorem pass_llllrrrrrrllrlrlrrrrrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7e1f0371d35e8dd7039bcc03737983706f0f0f38733686b66d0da731c1d3b4e60f38dc1b8f0da8039b71e06f1e0e786ee3c0f8e1ccd69cd80de61d8dcd8dc000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrrllllrlrl pass_llllrrrrrrllrlrlrrrrrllllrlrr

theorem pass_llllrrrrrrllrlrlrrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrrllllrll pass_llllrrrrrrllrlrlrrrrrllllrlr

theorem pass_llllrrrrrrllrlrlrrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f60fb80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrrllllrl pass_llllrrrrrrllrlrlrrrrrllllrr

theorem pass_llllrrrrrrllrlrlrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrrlllll pass_llllrrrrrrllrlrlrrrrrllllr

theorem pass_llllrrrrrrllrlrlrrrrrlllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6e3c3b1ae1da3646ec3ce1cce0378770dc46ee0ec6b6072cd35c59cb0379874d6d81b8e6d9e01ce3393696366d1b626cda38e41b38d935b168dad86b8c73c363690d5ad0371cdc1cf3836e1b36c0e6f1e06f1e0e786cd3501bb0ec6d6d039d8770d9cd3903671b26b68b473c356b435ad18e69a9b1b206ec3b1cd9c839d876366c0d9b4e68734e68e1cd34d8d591ccd58d668d99b036ce6878e368734d58d5986ce58d668d99ac1b2cd4d5a6b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1cf8f03cf06e3d1bae06e39e600e7c6e07c6e0f1e1b8e6e60de1e36c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrrlllrllllll pass_llllrrrrrrllrlrlrrrrrlllrlllllr

theorem pass_llllrrrrrrllrlrlrrrrrlllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7c3e0f1b786e06f1b83c786eb83ce1ccda0de61d8d9b4e6801d8d9cdc39b80d9cdc39b81b8e6e0e6e781b9e0d9cd3507378c36c6cd800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrrlllrlllll pass_llllrrrrrrllrlrlrrrrrlllrllllr

theorem pass_llllrrrrrrllrlrlrrrrrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7ec1f603e1f0798d6f0e98e6f00dcdd839e81cf4370f1c9b2c76353c7203b1b39ba1cdc06ce6e1cdc0dc737073c3ae1b239b706e7839e1b000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrrlllrllll pass_llllrrrrrrllrlrlrrrrrlllrlllr

theorem pass_llllrrrrrrllrlrlrrrrrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ce3b8f078e3a6a7391bc3b1b20733761d8d61e8dd80f61d3c1cddc06cb3963c726e2c074d7a37839bb00dcde60dc1bd0f0ee1b26b8d91d35b0eb61ae3003cc7c76351e8de01f46ec1cf40e6ec1b87393658ec6c9ae3901f3760dc0ee3c1e38e9e1d8dc46ee0f31ad801b3c6c8dd874e0d69cb343569b2cd61c3569b2c76364d99a1b51ad688e6ec1cf41ab4d963b1b26cce41e393658ec6c9e390d6b41d8d63b46d23761e70e6703569b4b350e59a6e2ce58700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x77cf0dc07f1c03f8e07d079cc7360f1c6f06b4d9a8378786ce58f1a6c1b4d58e99ce436a0ef0f078e39a6c6ce72073371e3647b0e9c0de1d351e8de06ad35672c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrrlllrllrl pass_llllrrrrrrllrlrlrrrrrlllrllrr

theorem pass_llllrrrrrrllrlrlrrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrrlllrlll pass_llllrrrrrrllrlrlrrrrrlllrllr

theorem pass_llllrrrrrrllrlrlrrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7d83ec0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrrlllrll pass_llllrrrrrrllrlrlrrrrrlllrlr

theorem pass_llllrrrrrrllrlrlrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ff983e01ff07d800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrrlllrl pass_llllrrrrrrllrlrlrrrrrlllrr

theorem pass_llllrrrrrrllrlrlrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrrllll pass_llllrrrrrrllrlrlrrrrrlllr

theorem pass_llllrrrrrrllrlrlrrrrrllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b4d966b0e364d6b45a35b19c9b4b1ccda369369cd1c721ad686ad68c72cd36a59cb0d8d90d5ad0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1acd668ce4da96369672c6d3638e4d6b45a1b51b589ad3659a8e390
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6e3c3cc6b6c1da730d9b8706ecdc0ee3878e356b403a75b076783671b06f383cc6b673406b68b4d9636786c6c9ab68ce40df1c1e636734e6c07a39e71b806e3c35ad0d5ad18d9a7361b1b2399b34e6c1cd39b0d8736370d5ad0d66cd1c073356d0d66d1c39a7361b46d48d73639c1cd8dc36a1b8f0d69b3435a6cd1c0d5a6d2ce580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e8dd9c0e7cc0e66c6d26b63391d9b0d9c70f19b51b4835b46d26ce38e47670e670d6d86b6306b4e59a0f8e1e336a1ad69cd0da7387074ed3703b8f06e38d6b406d4b396369cc71c9b5a2d06d8b3658e66e1b1b26ad68cd0dac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrrllrlllllrrl pass_llllrrrrrrllrlrlrrrrrllrlllllrrr

theorem pass_llllrrrrrrllrlrlrrrrrllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrrllrlllllrl pass_llllrrrrrrllrlrlrrrrrllrlllllrr

theorem pass_llllrrrrrrllrlrlrrrrrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrrllrllllll pass_llllrrrrrrllrlrlrrrrrllrlllllr

theorem pass_llllrrrrrrllrlrlrrrrrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7633c723e1d8d90d69cb3435a72cd1c3659cb1ae39371686d46d623d1bb073d81b2ce58f1b26e3341acd3658ec6c9cce390d6b075c3718e66c6c8e9ada1d70d9c7035a6cb358359a6d2ce586c0e59a6d4b3960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1fa1e0e678d9359a371d8d9035bb0eb86e30f61d35b407b0ec73383d1bb40d966b1cce39369603a7d874d7073770079bb381cf40e7cc1b8768dc4e671c8f31ccd875b0d6c600f1c9b2c74d4f1b21ab5a1ab568c72cd37169b2c363691bb0ec6cc3e46ed03966a6ccd36583659cb1ae3936586d0d6c6d26ce3391d9c39c70e66d1b621acd6686b4e59a380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrrllrllllrl pass_llllrrrrrrllrlrlrrrrrllrllllrr

theorem pass_llllrrrrrrllrlrlrrrrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrrllrlllll pass_llllrrrrrrllrlrlrrrrrllrllllr

theorem pass_llllrrrrrrllrlrlrrrrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x79b8371b6839bc1b4d9ac1b4e6c360ee637c073f03669b39607d838e726cb1d8d935c720f1a6ac74e3b1b21ab5a036a59cb1ab4d59cb0e364d5ad16836c669b2c6d399ac368da9359acd1c721ad68399cb1d8d935c721ad686ad68c72cd369672c363691d3c3b61b8c3d70798e66c0e59a6e2d36583966b1b8ce4da586d0e66c6c9ada33475b0d9b1c36786d1b521acd6686b4e59a381ab4d9672c1cb34da9672c360
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrrllrllll pass_llllrrrrrrllrlrlrrrrrllrlllr

theorem pass_llllrrrrrrllrlrlrrrrrllrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1be60f0ed86e2738e364798e66c3ad86b6303ae1b8c733636474d6d0ece1b38e06ad3659cb03a6b5b0799e0d9c6c1bce0f31ada73406b68cd3658d9c6c6d26b39a38e41ad8ce4da58e66d1b49b4e638e4356b40e66ece0f3873368379874db4d806ece0f31ada0f46ecf00d9c71c9b4b1ada36c4d9b1c6c81e8ddc780e6f3035b4e686d398e1ce370da8dac4771e0dc786d60f1c6b4d9b06b4e6c3603b4d86cd8e1b8e36b0d6b461f1c399ada0d9cd39b0734e6c36072cd35ad19a6cb00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7f4383cc6b75b07670e71b41f30e9da6c00f47cdf1c0e7a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrrllrllrllll pass_llllrrrrrrllrlrlrrrrrllrllrlllr

theorem pass_llllrrrrrrllrlrlrrrrrllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7e7b381bd01de8783c71e635b683b4dc1ccdc360dd9e07c70e66ada007e383cc6b79874dcd8dc0737c7000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrrllrllrlll pass_llllrrrrrrllrlrlrrrrrllrllrllr
