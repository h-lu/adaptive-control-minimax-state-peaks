module

public import PeakReview.Proofs.BoxHigh.Part096

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7572 leaves, numbered 752092 through 759663 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6e3c3a6b9a7381b9b1b8371b86b4d9a06ee3c0f8e1ccd9b1cd8039d9b81dc783c71ad36681bcc3cc6ce6c73601cd370d8d935a6cd1c723c71ad36686b4e68e1b3639b0dad0dad180
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllllrll pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cdd9c0e6ec0dd86b626bc33a91f1c3c71b60e66b4e6c1b4e6c380ece1b38e1e38eb0db18798e66d835b4e6c1b4dc36072b36c669b2c0f387337341ccdcd0d7361c1d35cd8dc0f38dc1b8f0d9a9b39a01d4ad39b1cd876686ad9a31ab99b0cea41ab9b0e393a9639c6e1acd9a1acd9a386cd8d9cd0dad0dad183cac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllllrl pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllll pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d35cd8e780dcd8dc1bc3c356cda03771c1e4d6e8e70e78039a7361d46da6a26da68b91b8f0f1a6b1bb0f1ac0e9c78e46ec3a6b06ad966b0371cd1e3706ad9a6c1cb4d4e6c6b43a80e6c6e1ab9a6d06cd4d9cd0ea1b4d37878d43ca8d6cb3511e3371d8d91ba39b0371d8d47a3706b34d59ac0f46e1cf06b34d68e6c6b06cd3668e6c6c356b34072ad669b2cd61c6d26d668b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1cde60dc3b8e1e38d5b36073357360d9a7361d41e635cd8e6c0d73783781cf0dc3672c734e6803cc7335a73606b9b1cd839b1ce1ab6681d3cd8dc0ee3c1b8e366c6ce6806b4e6c38d936cd17239b1b86b4d9a1ad3668e1b358d9cd0dad0dad180
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllrlll pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6f0f1a8e6ebc03956ba36c4dc5c8365c9d29d783678750e71d46b9a21e5435d2729e70e71d0e6761ae6c21e546b5cd1749d288
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllrll pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e6399e8e7b039be38035cdf039bb01cde60de83e1b8c6e33a4798d9cd39b035cd39b0736370ecd0039e7a1b81dc783719cef0f03b8f078e371ce46ec3a6c0379874dcdc37000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllrl pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllll pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x771c3c71b3c7237874d60399bb0f31ae0f1bb3806ec3a760e6f380d966cb1d8d939c71c80ec6b9bb0737406e6f306e0e7a1b8798e670d9b686d8c3a76c1d9e0d9e1b003a6a78e46f0ec6cc1ab96686b4e59ac386e2ce535b1b26ce38e43a8dad11e8dd839bcc0d669b2c76364e71c720e69b2c76364e671c86ad683b38738e1ccdb436d18798d6da0d734dc1cd370d81cb358db4669b2c1cb358db19a6cb0da80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cdf1c0e7a0f3c3706e3c3c6c9ab91bc3b86c81e38d9b91bb0ec6ba037878d91ba3a75b01cab99c726d8b901e70e66ec3a6b60e6f380367a3771e039bcc0737c7039e83b361b38e1b8f0dac36b187c70e66da0e6734e6c1cd39b0d800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllrl pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllll pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6ee3c0f8e1e3357340de61d3cd8dc0399b8747662752c733669cd8366c73781d9a0e6c73c1d46af1a688371c6ad9b06cd367343a86cd39b0e8ecc46bc6c7376039b1cf41b34d9ab039e1b86e4d4e9e1e39078d93572378770d90f2cd01ab55b3961749d4a0e66b9a1cce6c31adc33a91dc78371c6cd371ce40f1c6cd371cd06cd8f46f03acd01ad5b345c9d28752ccd9b1bb0e9ae079586ab99c7274b09abc7272c33a90e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlll pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7c70e66f8e0f31ccd9b1cde00f46ee3c00e67a3a799b80e6f301e8ddc7039bb035cd8e70736370d5cd341b8f0d6cd0d99b3721c1f1c3c71bc3c6c8f46eb600e66f0e68e6ee01e8de0e6f30359a9dc39c70e71c762003a6e6f306e077a1b8371e1d35cde60de80f3743706f0f0f31ada73606b9a73839b1b86d681bb8f03b8e1e38d9b1b39a003771c1f18e66f30e9ae6c73c03c6f8c000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrrll pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7e60f83b8f06e38e9d6c1d70d9c61be30f31ae69cd801ccddc1e3647a39d9b80379874d6e6073771c06e33a4e94d6b7073370ea1b3c3a8d6cd101e635e8ddc780e6f300d737c7039e81cde60dc3e3878e366e46e8e9e8073366d1cde03c731cde701cabc6e26e2e407635cdf1c0e7a037379837073d0f0f31ccd5cd81ad7360e69ce1d41d3cf0dc0ee31e3399b1e360000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrrl pass_llllrrrrrrllrlrrrrrllllllrrllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrl pass_llllrrrrrrllrlrrrrrllllllrrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlll pass_llllrrrrrrllrlrrrrrllllllrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ad68e3936a58e6c7361b586d626b4d9b0d8d90d66b4359ad1c3659cb1acd68e3936b161b586d62371e1ad366c1ad366c361b363674d4359ad0d66b47073366c7360e6c7361acd6839bc1cdd81ace58f1c9b2c1b3963c726ac36b01b2ce58d66b471c9b58b06cb396359ad1c726d62c36b072ce58f1c9b2c36b0dac4d69b2ce586c6c8ec6c9ad8d91d36c3b1b306b4d966b06b4d966b0d86b334d6359a6cc359ad0d66b47035a6cb3960d69b2ce586c0e59a6d62cd960e59a6d62d36586d0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6d68cd3658d669b4b3961b1b26b359a38e435ad0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6ec3b38738e0de61d35b603659cb1cce3936c583659cb1cce3936c6686d60e66d86d89b4dc36364767836786c3c71acd686b368e06b4d9672c1ad3659cb0d839bce073d076c36c63671b1b23cc73361ad9b436731c0770dc6399b1b23cc6b68769b0d9b1c0d669b2ce581e635b36835cd8e70736370dac0ddc781dc70f1c6b4d9b00d66d1c726d62c736370dac36b135a6cd86c6c836731c726d62d1b8f0dac36b4635a7361b1b21acd5a036b166cb1ad3659cb0d8d9359ad1c720
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrlllrl pass_llllrrrrrrllrlrrrrrllllllrrlrlllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrllll pass_llllrrrrrrllrlrrrrrllllllrrlrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6b4e59cb0d8d9359ad1c723c726cb1d8d935b1b21acd686b3668e1b2ce58d71c726d4b0dac36b10d5cb3435a72cd61c36b1669ad3659cb0d8d9356b46721c7588
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrlll pass_llllrrrrrrllrlrrrrrllllllrrlrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1acda38e4dac58dc786d61b58c6b4d9b0d8d90d66b34359acd1c3659cb1acd68e3936b161b586d630e66b4e6c1b4e6c361cd8e70d66b4359ad1c1e6c6e0dc786b4d9a0dc786cd8d9cd06cd8d9cd0dac06cb396359b3471c9b58cd06cb39635a6cd1c726d633436b06cd6399b0dac36b18d69b2cd61b1b23674d47a3706b4d59ac1ad366b0d86cd358e69b0d66b4359ad1c0d5a6cb3960d669b2ce586c0
  decide +kernel
