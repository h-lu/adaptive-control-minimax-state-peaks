module

public import PeakReview.Proofs.BoxHigh.Part072

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7732 leaves, numbered 564867 through 572598 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e33a6b9a7381e71c3719ab06f30e9b40ddc781f18d6ac1e8dd0734dc3636935671c8d6c6cc6b340f46e87386b58d668d99b0e6c6cd06d6359a359b0e6c7343566b1b34d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cdf1c0e7a0ed3986cd8e1b8f0dac36b44771c3c71b58399ad39b0734e6c3603b3c1ce361ccd5b4366d18798d6b683734e70738dc36a072cd35b45a6cb03cc6cd9a73606b9b1ce0e6c786b4d9a073ce383c9ad99a06cd39b0e364d66b467239b1b86ad46b364c6ccd363641cd8e6c368da935a6cd1c723719ad3646b4e4e1cb4d8d90d69cb340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllllllrrlll pass_llllrrrrrrllrlrlrrrrlrlrrllllllrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1cf3743703b8e1e33a79b1b81dc70dc66b4d9a06f30e9b9600de61cdcdd0f00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrrllllllrrll pass_llllrrrrrrllrlrlrrrrlrlrrllllllrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b8e3cc6bd1cf38dc0737c601b9be3073c0e6e878771e0f1c6b4d9b0399b3639b06cd8e6c356b40e9ae6c7381e71c3c66ccd006f3c383c9ade61cda1cdc00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrrllllllrrl pass_llllrrrrrrllrlrlrrrrlrlrrllllllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrrllllllrl pass_llllrrrrrrllrlrlrrrrlrlrrllllllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrrlllllll pass_llllrrrrrrllrlrlrrrrlrlrrllllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7e30ec6cf46f8c1cdc03761dc367370e6ec00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllllll pass_llllrrrrrrllrlrlrrrrlrlrrlllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x73e0e79e8781bc7839c73ce383a6b7473b073c0371cf8f001cde3c0de3c1cf0dc7378e06f0ec735800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrrlllll pass_llllrrrrrrllrlrlrrrrlrlrrllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7e87c0e71d8d78ddc780e6f300f37c7039e81cf4370f8e1e38d9e3646ec3a6b01ccdd8798d6d07a376700f46ed81cde701ccce4da58ed1b89ce38e407635cdd839bcc03cde60de073d0dc3ce1cce1b35b435b461d36b60f3386e336000e77a1e06f1e0e71bb8f03cc6b761d36873700dd1cee3c000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllll pass_llllrrrrrrllrlrlrrrrlrlrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cb3535ad169b2c3636935a72cd1c723669b361b1b49ad359a38e473639b0d66cd0d69b3470d9b1b361b51b521acd5a1ad39668e1b58b3658d969c6c9acd0da8dad10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x73d0f0f8e1ccd9b1cd81ad9cc737039b1cdc1ad366a074dcd8e703ce31e339a6c6cd803b1ae6c736079b1b8371e1b34d9b01bb8e0f26b66c738073639b0da8dac4d69b35871b239c786b4d9b06b4d9b0e1b3639b0d6a356a603771874d6cd8e701e37981cf0f0da6b1cd360e69ac6cd86b5a0d9b1cd86cd3646cd364d835b3639873636365a1b3358d6681e339a6d1b360d9cd1cd86b35a0e6c6e1b34d91b34d9360f38e1b8cd586b58d668356b4669b2c6cb36364d6680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1dc783c71b36366d0399b3b1b23d1d3c06e3a639bc0d69ace580f31ae6c73701b9ba1b839e87878e4d58e69cd00d9b1b361b46d49ad3966a38e46cf1a8f1b835a6b350d69b35870e69ab1cd36686d686ad68c0d9b1ce61b586d689acd3672c3636473639e0d69b3583669b361b0f1a6cd1b8e686ad686b359a381ad3966a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e8de71b80e6f8e0366b4e6c1b4e6c38736370d6b4356b461e6c6e0dc786ad683c71b34d9b06cd8d9b0da80f34dc1b370d86e3c359b3435a6cd1c1f1c399ad3668399b3639b073639b0dac06cb396359ad19c9b52c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrrllrllllllrrl pass_llllrrrrrrllrlrlrrrrlrlrrllrllllllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrrllrllllllrl pass_llllrrrrrrllrlrlrrrrlrlrrllrllllllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllll pass_llllrrrrrrllrlrlrrrrlrlrrllrllllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7c635bb0e9ac3c6e0378dc37073c3c39a6b1b3603771874d6cd340e9e1d351b8e7072cd359ac1cb3535a6b0d86cd358d9b0d66b0d69b31c1ce3c366c6cd0d9b1b346ad0d9a69ac6b340dd1ce1cf06cb358e69ac1ab358e69ac36a1cd358d9b0d69b30d69b31c1e3366c6cd0d9b1cd1ab439a69ac6b341b4b3963569c726ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x78ddc780e6e835cd8e6c1cd8e7835a6cd41cdd0dc366cb1d8d4d9a0e69ab1b39a1b5a079e878371c6d36367340e5b8e68f1b06e398e70d669b3600f38dc1b8f0d9a6cd81e38e66d1b3a6a0d9ce478e61acd5a07c6396ce68f1b0378d8e70738f0d9b1b3601ad366c38e4d5ad168d9b1b3986b5a1ab5a31acd366c3636a40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrlll pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x733678d473703c6c73781ad3672c0e6ee073d07393658ec6c9cce3641e39365a3b1a9d8da4356b40f3760dc1bc3c3c726ac74cf1b206e33b1ae1d635986ec3a6b03761d8d9c1ba39c1b2ce58d99a6b00d69acd471c9ad68b46d3658ec6c9ae390dad0d6b44e59a6cb4d61b1b483669b3961b1b26b3568ce4734e68dc76364356b4359cb3470d9672c6b34d686d46d621acd5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6ee3c0f8e1ccd9b1b36037987635cd8e6f0039c6e1ad686ad68c6cd366c3636a478e3669b360d9b1cd86d0d9cc73706b4d6686b4d9a8e03c71acd9a1ad39a386cd8e6c36b0dad11ae6c7360e6c7386d60e6c6e1ad366b06cd366c3606b34da9672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrlrl pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrll pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f1c399bcc3cc6b9b1cd80f46ee3c00d7a39e7a1b80e6f8c0737c7039ba0f3639e81cf0dc3669b4d81b8f0ec6a6ce46f0ec6e20e678e46f0ec6b06b4e59a0771c3c66cf1c8de1d340d6ec3a6b83c6e07a37439e0d966ac734d9a003a79bcc1b81e71c3c674dcdc3703b8c78ce69b1b36037473ccc00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrl pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrllllll pass_llllrrrrrrllrlrlrrrrlrlrrllrlllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x76364d71b239e1d70e71835a72cd435a6cb3961c35b19a6d2c78e368da4da73471c86d686ad688ddc1e6366d07a3a769b01ae2d3658e66c6d26d398e3907338e4db1636d1b626cf0e36435ad06b69cd0da6e1c39c6e1b5a1ab5a23b8f078e35ad078e3669b360d9a7361b039669b58b36583966a6ad68cd36a586c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x771e0f1c74e3b1b23761e70e6700f1c6ece0f8e1ccda0de61d36d39c01bcc3b1ad6d03c6ecf00e71c726da2c6b6c35b1399b86c6c80f31b3d874ed81cde7006b9bb8f01cde6039bcc1bc1d9b836786c3c71acd686b4e68e0f31ccd67341ae6c7360e6c7386d400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrrllrllllrll pass_llllrrrrrrllrlrlrrrrlrlrrllrllllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x737c7039bb03cddc0e7a073d8370ec6c9cce391e635c35b61b6206e3c3cc733686b69cd0da7387074ed3703b8dc1b8f0d5ad00e9d6c1e66e0d9e1b06f383e387335a73406d8b3658d9e1c6c9acd68ce40771e0f1c6ed83b3c1ce360de70798d6cda00e66f8e0f8e1ccd9a73603761d3cd8dc01bb0e9e6c6e039be380e66ad686b39a31cd8e6c36a36b11ae6c7360e6c6e1b50dc786b4d9a1ad366c3800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrrllrllllrl pass_llllrrrrrrllrlrlrrrrlrlrrllrllllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrrllrlllll pass_llllrrrrrrllrlrlrrrrlrlrrllrllllr
