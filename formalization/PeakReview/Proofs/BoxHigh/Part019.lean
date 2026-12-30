module

public import PeakReview.Proofs.BoxHigh.Part018

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7955 leaves, numbered 147470 through 155424 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6f1cde3c078f1b787370039bb078e79e01bc78371b8e6f1e037878db8e6c00e786e3c6dc73603761d8e73639a01ce770371cde380de37078f0dc7346cd81e3c366c6cd8366c6cd86cd3506e6c7360f1e1b34d90f1b46cb46ccd3600de3781e3c3761d8e73639073ce0f31b358078f0ddc1e6366b073b0da6cc0dc78db06ec3b1cc1b399a369a6c359a6b0d9a6b1b3400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrlrrrl pass_llllrrrrrrllrlrlrrlrlrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrlrrl pass_llllrrrrrrllrlrlrrlrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrlrl pass_llllrrrrrrllrlrlrrlrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrll pass_llllrrrrrrllrlrlrrlrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f2a54
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1acd8d6359b0d5a8d65b318d9a3669a9ac6b31acd0d56b48d5969a9acd8d44
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b34d4d8d936668d9a6b1b3435a6b3435a6b3470d9a6c6cd8751ad48d9a6b1acd86cd351b34d4d86cb363660d56cb350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4d4e393658d99a6cd0ea356b44d56c9748d9a6c6b346b4d46cd35361ab3350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b39a6a39a726ac3966c6cd0e66c6cd1acd835669ac6cd1acd8d60d59a6b1acd86b363586cd358d66c0d66c6b1acd86b363661acd8d98d960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1add1ce1cdc0f1b86e1ad358d9a39b1ac0dc7873636366c1ce36366c359b1b340e73639b078db0d9b1b341b639b0d9a6a3669a9ab03669ac6cd1cd8d61b34d8d66c1b34d8d66c3669a86b363668d58d966c1b363668d968d99a6c35669ac0e9ac6cd1cd8d86cd36359b06cd36359b0d9a6a1acd8d9a3658d966c1b363668d99a3666a6c35669ac1b34d4d8d936668d9a6b1b340d9b1b346cd351b34d4d61ab363661ab36366359b06b34d63668d9a6b06b34d63668d9a6b0d669b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrlrrrl pass_llllrrrrrrllrlrlrrlrlrrrllrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrlrrl pass_llllrrrrrrllrlrlrrlrlrrrllrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrllrlrl pass_llllrrrrrrllrlrlrrlrlrrrllrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrllrll pass_llllrrrrrrllrlrlrrlrlrrrllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x754ab99a6c6ccd8d61d46ad6926a2e4
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d52ada59cb1ad359a38e4da961c6d49ab659a8b42
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1db52cd454
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x78dc39c3669b1b360d9a6b1b361b2d90d9a6cd1b1ab4c396cd346cd34d61acd8d98356a6726b1accd635a0d9a6c9ab1ab31b3346cd358d9a1aad9a6c0d9a6c6b34d61b51acb5930ec6cc6b361ce39a1b36358d66c1b36358d66c359b1b306b363668d96a3669a9b03aa55b2d98e3564d683566a6cd361d46d689b52c6b3636635635670d99a87950
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cacd5ad169b4b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6e398e70d66c6cd0d66c6cd1b3350d9a6c9ab1ab34399ab1ab361b34d60d66a71c9ab46ccd36683666a6c6c9acd1b33636686b35683669ac6cd1b34d61acd8d9a1acd8d9a36a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b8f0da36a4d69cd871c8e66b4e686d39b0e1cd8e368d5a435a72cd0d69cb351c35ac5a6cb1acd3536686d61ad688f331ccd86b63661d3639b06cb358d9a6b06ccd358d9a6b0dad06b36358d66c359a6cd0d669b346c0d5a6d4b3960e59a9ad68b4da586c359a6b361b1b49acd4e391b34d4d63598d99a1ab5686b4d668e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b52ce58d69b361c726ad68b436a36b13569b2cd61c72366c731ad46ad4c6acd8d91b36366359b06b4d66a1cad359ac386b34d6359b0d6b4359ad18372cd0d69b2ce518ead1669b34d4e364d968675239b1b34734d86b3636686b363668d5a86cd35356356686cd8e63563566c3669ac1b52cd58d99a6cd06b3533935636669b3436b06cd358d9a3669ac3569b34359a6cd1c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x73d0f0f3c3c1b8ce6c6cd1b3606b66c7360d9b1ce1b34d9074dcd8d83b31ccd80f8c6b71cd1cd81b9b1b839c71b34d906ee30e9ad81cd8e68d9b0d66c6cd0d66c6cd1acd43669b26ac6acd0e71c6ac6acd86cd3580ddc61d35ac1e3741ce38d968d969b0d59a6b0d69ac6b36073365a365a6c359a6b0e9ac6b360d9a6b1b346cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d98e66ac35b1b3439d1cd83566c6c9acd1acd8d60d59b1b31acd1acd8d61ab4d66c0d66c6cd1b34d86b3636686b363668d66a0dc6c7386cd36366c1b34d8d9b0d9a6a1b363663563566c0d69acd1c726b52d1b34d4d8d64d99a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6b746ecc1cf039ba1b86e69c8e666ac399b1b343a6b473603719d35a3a6b0dc7341ce8e9ac3c6c359b1b346cd3603e31adc73473606e6c7839c71b363660396cd391b34e4d58733363668758d9a359b06ace364d68d66c6b06acd8d9359a359b1ac356b341acd8d68d9a6c356c8d669b3475073639a366c3669b1b360d9a6c6cd86cd350d66c6cc6ac6acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrll pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4e68e3936b458e6c7386d61ad689b34d9a3636435ad0d5ab463659cb1ab334d61b1b52399ad351b34d361acd8d9876366359b072cd4d69ac1b2cd63669ac3686b34d6359b0d69b3435a6cd1c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b8f0f31ada73606b9b1cd839b1b86b5a06f38dc0f8c733669cd00e799b81dc783c71ad36681be30e9b9b1cc06d39c38d9359ad19c8dc71ab5a1acd68c6cd8e68da369037c61d37363981e3741bc38d9a9b360d9b1b361b4366c7346b351acd4e0dcd34734cd586cd8d981cb66c7360d9b1cd86d60e71c6ccd46ccd4d83ccc733561ad8d9836a59cb1ab33536680d6e8e75839e81e374370d734d1cd3361b363661d8d6366c06e33a6b47361b8e6839d1cd86e361acd8d6359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrll pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x78ce9b9b1b0766399ab06e8e740ddc61d35ab078dd0738e35a6a35a6a70d59b1b235b1b31acd80f1ba1b86b63668d66c39b1b341d8d9a359b0e6c734359a6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1cdf1c0e7a0dcd8e70738dc36b41b8f0d9a6cd83669b361b0771e0f19b34d9b035b3639b06cd8e70d66cd00ee3c1e38d66b41ccd9b1b360d9b1cd86d41e635cd8e6c0dcd8dc1ce38d69b3406b5a2d36963669cd86c6d49ad3668e3903cc6b673473606e6c7839c71b3636681be30e9ad606ce68f1b0d66ad0d69acd1c359b1b346d46d48e71c6cd351b34d4d86acd8d981cd8e70d69b360d9a6cd870d9b1b346ad46b3530e66cd346cd34d586b363660e59a6b2d3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrrll pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x73cdd83703b8c78ce9e6c781f18e5b3639a06e8e758037473cf0f00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrll pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7952b36969a9acd98d68751b5a689b52d1e3663668e787360d666b4d0e669ac6ccd8d686d90d96b266d307951aad65acd19d49a89aad69a2e90bd2a4
  decide +kernel
