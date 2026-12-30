module

public import PeakReview.Proofs.BoxExtended.Part029

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7652 leaves, numbered 232578 through 240229 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrlllllrlrllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6f38f1c0e71e1cdc3c1ce371b81bad18da375a31d0fe06d68cd9e1b3c1d8ec073a672e4dc6e1b8dc01cb92f8f035a73346cd8d9b06cf0d9e0eb1d60366b4d9a6cd839726b8dc35b1b800369cb939c6e370366e79720ec35dac3cb907600
  decide +kernel

theorem pass_llrlllllrrrlrlllllrlrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l.l.l.l pass_llrlllllrrrlrlllllrlrlllll pass_llrlllllrrrlrlllllrlrllllr

theorem pass_llrlllllrrrlrlllllrlrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b36366b4d3669b340ec761e3b06b474e8ec760d6c0d99e35cb0763b43b475a0ce9d1d63ac1c0
  decide +kernel

theorem pass_llrlllllrrrlrlllllrlrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l.l.l pass_llrlllllrrrlrlllllrlrllll pass_llrlllllrrrlrlllllrlrlllr

theorem pass_llrlllllrrrlrlllllrlrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x737683c9b9c0d66eb41b66e436cd5a80f91e86db36366c37380ddb2700
  decide +kernel

theorem pass_llrlllllrrrlrlllllrlrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l.l pass_llrlllllrrrlrlllllrlrlll pass_llrlllllrrrlrlllllrlrllr

theorem pass_llrlllllrrrlrlllllrlrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x738f1e82dc6f1e161e35e3c3c783078e3c780
  decide +kernel

theorem pass_llrlllllrrrlrlllllrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l pass_llrlllllrrrlrlllllrlrll pass_llrlllllrrrlrlllllrlrlr

theorem pass_llrlllllrrrlrlllllrlrrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x73c3d60ad5a72f1e136874e8ad35a6b47b078f09b414f1c763a1e7074ba4f47a06b972738d9b80db60de5c86db035a751cb9366e1b3701b6c1e3cb90db603f09b47ce136d68c1aec761374e88db3639c6e0f81b5a6b474e80366b358e9d0c6cd69ad35a1f1e01b359ac74e86366b4d69b343e3c01f1e85798f30a3e8f42bcc798500
  decide +kernel

theorem pass_llrlllllrrrlrlllllrlrrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x79c2b674e86d3e3c26d053ce174ba4f1e0793a39c3cb93ce06dc1f90db039c6e3740d9acd63a7431b35a6b4d687c7806cd66b1d3a18d9ad35a6b43e3c01dd3a28f8f0aec798500
  decide +kernel

theorem pass_llrlllllrrrlrlllllrlrrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l.l pass_llrlllllrrrlrlllllrlrrllll pass_llrlllllrrrlrlllllrlrrlllr

theorem pass_llrlllllrrrlrlllllrlrrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x778a36e5c9cb903b8d1ada71cb9397203c78758dac0f47a13671b6c386ce36d5a8706cd8d9b0d66c6b36075a3ad0ebce1875e70c0366d71e1ae3c0d9b1d8e3b1c03b34766b1b3960798ed3681d663cb93c8c3b31d9cb181e8f426ce36d5a870d9c6dab0e0de866c6ea33706e9d0cd8dab519b80eb475a1d79c30ebce1806cdae3c35b1e072ec71d8e00
  decide +kernel

theorem pass_llrlllllrrrlrlllllrlrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l pass_llrlllllrrrlrlllllrlrrlll pass_llrlllllrrrlrlllllrlrrllr

theorem pass_llrlllllrrrlrlllllrlrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e71e3c136b4d68d9b1b36039b5a6cd36680f25e370ee1b7039c7a37406ce5a72d1cce6399cc06cd9ad399a733600fce11f9c21b6cd8e71ce0e71ce036d9b1cce61ce39c00
  decide +kernel

theorem pass_llrlllllrrrlrlllllrlrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l pass_llrlllllrrrlrlllllrlrrll pass_llrlllllrrrlrlllllrlrrlr

theorem pass_llrlllllrrrlrlllllrlrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ce3c70ba787b0788
  decide +kernel

theorem pass_llrlllllrrrlrlllllrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.r pass_llrlllllrrrlrlllllrlrrl pass_llrlllllrrrlrlllllrlrrr

theorem pass_llrlllllrrrlrlllllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r pass_llrlllllrrrlrlllllrlrl pass_llrlllllrrrlrlllllrlrr

theorem pass_llrlllllrrrlrlllllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l pass_llrlllllrrrlrlllllrll pass_llrlllllrrrlrlllllrlr

theorem pass_llrlllllrrrlrlllllrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x762e4e99b0e71e3839acd9c1c69cdc8e31b4d68e71ce1e3c39e036d5a8368d9b3878bc61b6c1d072ce71ce0d78c36ac72d35a399cc733980f0dc9c74d669b34d681c3c761f074ec3d81ec2f446b4d68e6731cce60d99b386ccd986b35a359ac06dc1e2cd8d69ad1cce4d9c86b36639cc359ac73580db00db1c74e1b398e7b035b31adc0738e4e6d873b01b38f18d99b30d99b1b66c386ccd8dad5a870371b361b35b06b6366c39b3600
  decide +kernel

theorem pass_llrlllllrrrlrlllllrrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b8dc36c6e0dc6ec1cd8e76039d87386cec39ad80d9c76386ce3c61b363b1e0d9b1e6c381b38db19cd90dc74cda839c6ec1ba37073370d9b00
  decide +kernel

theorem pass_llrlllllrrrlrlllllrrrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6e36371c35c6ce1e36703b1d87638798d74c3b1e60366b4d6873398e6730d99b4c6ccd980d9c39c73878dc3c781ce393b1d8763b01b5a6a399c9cce46cce63667301b83b61b36d076c35b81d9b90d99cd69ad03b361ae6cd601d63ad397230eb1d9ac60e9d1d3a072d3968e6731cce60d9c6ce1b38d9c1ad35a35a6b406b6d60763b83b1dc0f3879ad81d8f3603b1d69874f3074e8f40e5a6b473398e67306ccd9c3666ce0d66b46b35a03b680
  decide +kernel

theorem pass_llrlllllrrrlrlllllrrrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6cd69ad1ae4d720e34e6cd8d69b41c68d73398d9cc371b1b8e701b6ad41b46cda8d9cc7361e39c3c6e036d5a839a0
  decide +kernel

theorem pass_llrlllllrrrlrlllllrrrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.r.l pass_llrlllllrrrlrlllllrrrrll pass_llrlllllrrrlrlllllrrrrlr

theorem pass_llrlllllrrrlrlllllrrrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x766c2ecc4f61758c3a674c74e3c0
  decide +kernel

theorem pass_llrlllllrrrlrlllllrrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.r pass_llrlllllrrrlrlllllrrrrl pass_llrlllllrrrlrlllllrrrrr

theorem pass_llrlllllrrrlrlllllrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r pass_llrlllllrrrlrlllllrrrl pass_llrlllllrrrlrlllllrrrr

theorem pass_llrlllllrrrlrlllllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r pass_llrlllllrrrlrlllllrrl pass_llrlllllrrrlrlllllrrr

theorem pass_llrlllllrrrlrlllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r pass_llrlllllrrrlrlllllrl pass_llrlllllrrrlrlllllrr

theorem pass_llrlllllrrrlrlllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l pass_llrlllllrrrlrllllll pass_llrlllllrrrlrlllllr

theorem pass_llrlllllrrrlrllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1d3ac3a79c0e71ceb40e7a1b0
  decide +kernel

theorem pass_llrlllllrrrlrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l pass_llrlllllrrrlrlllll pass_llrlllllrrrlrllllr

theorem pass_llrlllllrrrlrlllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d75a3ad0a3eb47a142
  decide +kernel

theorem pass_llrlllllrrrlrlllrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7b475a14f1e169cd8f38e7826d69ae46cd8d9b00f859e8f431e70b9e1cec1ce3e039d46b935c8d9cc6ce600ff0876bb1d840fa3d0f1e833ac758758eb4187d17a26758eb0eb475a0c10fa3d0a6ad99d3a3a7431ce3c39c783d17a236a6b4e5a1ae4d72359b31acd9806ba71d3863c5e26c6ad4e5a6b435c9b46cd98e6b007a738d9b0f83b1d610ead9cc7361d8f0758f081d99d63ac3ad1d6830ebb1e1d68f41820
  decide +kernel

theorem pass_llrlllllrrrlrlllrlrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6eb47a1d68f418d99b336369ad1c35b1cd8e0d99cc72f1e0f1788e6b5a6b406b98d9b1cdb4d8035a6b3635ad3a1d3a3b1d8074d5ba4e9c74e01d99d3a3b1d830eba71d8f0600
  decide +kernel

theorem pass_llrlllllrrrlrlllrlrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1aeb475a1d68eb418f47a1e26c6ce5e236371b4d8e6c7381b8366c6c6d8d9c738e0dc0d66c7339c73873c39e036cd69ad01bc4cd8d9c72e70738e70e7873c07366b4d68035a78f0e7839d873b03d87a1e8f40d69a9ad35a1e63cc3ac75806b4e787873c3c1e8f0f446cd69ad0f31e61d8ec01f61ec1e8f419d3a3b1d830fb0f0f47833a74763b0600
  decide +kernel

theorem pass_llrlllllrrrlrlllrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.l.r.r pass_llrlllllrrrlrlllrlrrl pass_llrlllllrrrlrlllrlrrr

theorem pass_llrlllllrrrlrlllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.l.r pass_llrlllllrrrlrlllrlrl pass_llrlllllrrrlrlllrlrr

theorem pass_llrlllllrrrlrlllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.l pass_llrlllllrrrlrlllrll pass_llrlllllrrrlrlllrlr

theorem pass_llrlllllrrrlrlllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6cc
  decide +kernel

theorem pass_llrlllllrrrlrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r pass_llrlllllrrrlrlllrl pass_llrlllllrrrlrlllrr

theorem pass_llrlllllrrrlrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l pass_llrlllllrrrlrllll pass_llrlllllrrrlrlllr

theorem pass_llrlllllrrrlrllrllllllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b3a6b9c678f061d35acc1d78a8f418d9c6b5b1c3a3b313b34c74748e9668399d3a33d131cf0d69a0f334d961db19a6c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllllllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6cd69b61d98db606b68dac6da06d36c369be3c181e9d14d5ad3533c50ea6ad59423666c763c370e9c70db4786d8e0d5b34e591d1d689cb90369da35a6d83b46b60d69af8f061ad35f47a0c0e9d5191ab6d83b19c9b638db1c1ae5c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllllllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b33671b6386ce36c70736370dad870dc6e1b68e06cce74e8e9d035b1ac735a6a6b4d40d73961b3639b356035d3a3a7431e33c636366b4d46cd8d9c366c73806b9c74e86359a6cd58e59cb003c71c9e38e46cd878ce6399b0ec71ce1b8e3703671b5a1ad86cdc3c1ad34db1b3960d6e0d6cd87403671b38d98dc6cc366e1cd8e1adc36703cc7339b0763b0766356d360ec7601b3636399c726ce38e4762cec580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.l.l.r pass_llrlllllrrrlrllrlllllllrl pass_llrlllllrrrlrllrlllllllrr

theorem pass_llrlllllrrrlrllrlllllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.l.l pass_llrlllllrrrlrllrllllllll pass_llrlllllrrrlrllrlllllllr

theorem pass_llrlllllrrrlrllrllllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x770ee0ed8776039f3074edc603a7c61d3cc1ea3d40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.l pass_llrlllllrrrlrllrlllllll pass_llrlllllrrrlrllrllllllr

theorem pass_llrlllllrrrlrllrlllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7a3d0cd35a6cf1b3878dc1d366c3a6b607a3d0f47a01ad3678f0e783a761d3b03d1e87a3d0075da3b428ebb47685075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrlllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l pass_llrlllllrrrlrllrllllll pass_llrlllllrrrlrllrlllllr

theorem pass_llrlllllrrrlrllrllllrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d67c54eca3a750aec7615a6cd8d93639c784d9b21d8f0ad3659a6a6cd41e8f07a3d08d99a6cd36636cd0d6c3669b61d8356b1d874e0d5b2c761d4e84355ab4d999b343569ab583346ad6c71d89d2c74b20cd0eb3d3b0e9d0a796668754ea160
  decide +kernel
