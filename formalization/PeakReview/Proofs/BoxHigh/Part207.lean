module

public import PeakReview.Proofs.BoxHigh.Part206

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7535 leaves, numbered 1603129 through 1610663 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1d8dcde0f1cf3803739e780f1cee39a01f0dbb03b86c9b8da35b447c6d83c786d43c786b4d46cd364e00f3c1bc73cd8e681bb0ec6d601cf876372c1bb0ec6d039bb073741e69a3c66ac399a6cc36c6cc6b3600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l pass_llllrrrrrrllrrrlrllrrllllrllrrlrrll pass_llllrrrrrrllrrrlrllrrllllrllrrlrrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cddc0e6f8f00f377039be3c01e3c3c69ae479c3639b51ada2078f83b86da1b66cd0e69cd861f1e0d9ad3668366cd8d9a1cd8e6c36a0379c1f1e0d9b5a06f8f03e3c1bc3669b206b68b394e69cd871b526b4d4b406e6f8f01e39e680f87c1f1e0d9b58366b4d9a1cd8e68e0f8e1bc365a873356359a03e1bd81f1c371b34d439c6ac72d343ac73346ccd6073e3683b4d1ccd60f1d61b4d9839a726c6ac9acd1b33635a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrrlrllrrllllrllrrlrrl pass_llllrrrrrrllrrrlrllrrllllrllrrlrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrrllllrllrrlrl pass_llllrrrrrrllrrrlrllrrllllrllrrlrr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l pass_llllrrrrrrllrrrlrllrrllllrllrrll pass_llllrrrrrrllrrrlrllrrllllrllrrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1be3e03e3e073c37c781f1e0dc6ee0f31cd60dd87636601cfc3e03f0de078f0e71cd8738d800e7e1be01df0737603c7873bc39b03cd8e6c1e3c369b1b340ec6e6c7341b9a68f1a6ac00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrrllllrllrrl pass_llllrrrrrrllrrrlrllrrllllrllrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrllllrllrl pass_llllrrrrrrllrrrlrllrrllllrllrr

theorem pass_llllrrrrrrllrrrlrllrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrllllrlll pass_llllrrrrrrllrrrlrllrrllllrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b4ab569b52ce51726d4b0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cd8e68d58d598d99a8d599ac6cd0d69acd0d59a9ad361c3669b1b346c6b3523669ac6b361b3351b34d4d86acd358359ab350
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x78e7c6c0f1e36b036736366873639b0d99a8736398d58d59a1b8d58e5a68d666b03e3c1b8d9a6c8738d968e69a9b07668e66c3669ac1b34d4d8d59359a3666c6b40ecd1e33561ccd3661b6366359b06ccd8d9a3669b06acd358d9a359a6b0d66c6cd03761d8d86e8e6c1b34d63668d9a6b06d366359a366c6b0d69b1b341b36358d69b0d669a8d66c6c9ab03565a6ac6b34d61b1b5a26b34d93391acd8d9a35636598d666a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrllllrlrllrlll pass_llllrrrrrrllrrrlrllrrllllrlrllrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6d4b394e569ad3586726ad4b0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7379e039cf8f00d71b49b4e62e46d6d0d9cd8639b1cd86d46ad483ae1ce27336a35b447c78366d4371ad3668734e68e06ae5683e3c1b35a6cd06cd9b1b3439b1cd86d41f1e0dc6cd350e71ab1cb4d06d68b394d99a99b26ad0734e6c38e4d5a968e69c9b1ab26ccd0da83c73cd06f0ec6d81b366c6c8e6c7346c39a69b1acc399b1acd1acd81f1c39e1ad350f1c6ac6b3436b1b346ccd60d5966ac6b34d6075a399b0d9a6b0da6b1b34359a6b1acd83666c6cd1b34d86ad3640
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrrllllrlrllrlrll pass_llllrrrrrrllrrrlrllrrllllrlrllrlrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e63b43b4e6c1b8f0e0ec6da73606e6c7360f1b86ad680e569ab5a2d36a5835b169b52c78f0e36a4d69b345c870f1e1b5a1ad36689b36366c38da91b8e6c3669a8d9a6c9b0d99a9a6cc1ab95a1cad3659ac23b86e6c7341ce69b239b1cd1ab07c70d9ab0d9b1acc1b363668e364d65a35666b1b341b8e6c356a35a6a635669a8e5a69b31acd0d5ab41cd34d8d98d66c359b1ac359a6cd0d9a6b1acd86d40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f1e0d9bce0f8e1b56d0377079e0e734d9b00371bce0f3c1ce6c736037c781f1c366cd3501ce7c780f1cf8d80dcd39b073639b0d86d8e6c359b23669b3461b366c6cd0e6c7346ac39a726b1ab3403f0f81cf0df1e07c70d9b335073cc3b1b34078f0e79876399a1cec369ac0f1e36b06ec3b1b06cd58d668d99b0d99ac6cd00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r pass_llllrrrrrrllrrrlrllrrllllrlrllrlrrl pass_llllrrrrrrllrrrlrllrrllllrlrllrlrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrrllllrlrllrlrl pass_llllrrrrrrllrrrlrllrrllllrlrllrlrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrrllllrlrllrll pass_llllrrrrrrllrrrlrllrrllllrlrllrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad36a59ca2e4dac58d69b345c9b5a2c73639b0da8d5ad13669b271b21b1b5a272cd365a6b0ce438
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b4b3535a6d4b3945c9b58b0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x73771e039cf8f00e66b4d9b073639b0e1cd8e6c356ad0d69b3511b66c7360e6c6d86ad6836c7361b34d9a1cd363668d80f3637078e356b41e33669b360d9b1ce61b41f1e0d9b36366c0d9b36366c1cd8e6c35a6a06d4b394d69b361726b52c0f8f06ce99cd1b3606cd9b1b360e6c7361acd8d907c78371b36366839e1b34d4734d4d606d358e66c3636b44d69a99c8d9a6c9ab1ab31b3341e398e6c35a6cd0d9a9b3618d9b1b346c6ac8e6c7346ac6ccd4d1ab34d60d66acd40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1bce0f3875a7340f61d3cd8e6c0366e1726b5a2c78f0da8d5ad13669cd871b4835b51ada2734e70e364769cd8366e1c371e1ad686b4d9a21ad683cd8e6c1cd8dc36b41be0f0d69b3658366c733721c1e6c6f80f1e1b35369b03c678d4d68e99cd06ce9a8dc738356ad01b2cd4d69b351726d4b06b3668b4da96366c6ce6871b589cad359ac3390e0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrrlrllrrllllrlrllrrlrrl pass_llllrrrrrrllrrrlrllrrllllrlrllrrlrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrrllllrlrllrrlrl pass_llllrrrrrrllrrrlrllrrllllrlrllrrlrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.l pass_llllrrrrrrllrrrlrllrrllllrlrllrrll pass_llllrrrrrrllrrrlrllrrllllrlrllrrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cdc8d9d8d436a3572b44d96729ae3935b16871b523d8798f07a375b01cad37169b4b06cda58f1b2738b90e1db436713c7871b523b37078e361ccd5ad0d69cd860d5cad0d5a6da2ce510d6ad0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e6f06f603c786cd58f19b903c71dc353c6d23a761d73439e181bc3b87330f9c1e63b40e569b8b39603e3c1cce9c768dc46ec3b38733806cdd9b0771e0e71b581be3c0f8e1ad9a73600f46ed39c073771e01ce38d9356d168d9b5a1b4e689cd8e6c38da900d69b4d9619c9ab95a2c78d9399723b86b1ada35b4436a3572b44db459cb1cd370e364d66cd16871b520
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.r pass_llllrrrrrrllrrrlrllrrllllrlrllrrrl pass_llllrrrrrrllrrrlrllrrllllrlrllrrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrrllllrlrllrrl pass_llllrrrrrrllrrrlrllrrllllrlrllrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrllllrlrllrl pass_llllrrrrrrllrrrlrllrrllllrlrllrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l pass_llllrrrrrrllrrrlrllrrllllrlrlll pass_llllrrrrrrllrrrlrllrrllllrlrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e3c399b1b360dc6d1b361acd364366c6cd1b2d46cd35360f1e1b34d46cd35361b2cd35835a6a5c9ab1acd35a0d66c6cd1b1ab26b3351ab3358d9a1b5a0d59a6b1b346b34d61acd36686b4d8d9a383669a6cc6b346b363586b4d8d9a1b34d6359a3666a1acd8d9356356683655ab2d35835a6b345c9b52c6cd3536364d66870
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x78e38da4d69cd85c8dc6ad686d39b0c736366c36a356b4436a3572b44dad16729acd364e364d96871b523c786cd8d9a1b36366c36a1b3636635635661e38d58d969a35666b072b4d59ac1ab52d35636669ad0e1b334d9a3669b0d5a8d5a6cd10dad0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cad356b459b52c2e4d5ab458d9b1b3471b526acb46cb34d4d6686d46ad5a26b35359b0e3690
  decide +kernel
