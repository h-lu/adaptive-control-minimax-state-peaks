module

public import PeakReview.Proofs.BoxHigh.Part065

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7638 leaves, numbered 511602 through 519239 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x73379874db36073771e00e6ece0737981ad8da4d9b1c723b38738e1e38dac36d1039be381cf41e6c6e0dc786d60f1c6b4d9b06cd366c360f8e1ccd69cd81b366c7360e6c7361acd6807c70e66b5a0e66cd39b0734e6c3683b1ae69cd81e6c6e0dc786b4d9a036b459b2c734e6c36364d69b3471c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6e3c3a6e1db0dc46ee0f3873360378770d986ec3b1ada072cd37169b2c0de70798d6d39a07a379c6e01ce36364d66d1c72366b3686ce68e1cd8dc36a36b1073368da4da731c723b4d86cf0e1b8f0dad0d6b460d69cb340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrlrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x74dcd8e780f3760dc1b8f0da6ac733c7203771e07c70e66f0ec6c8f474ec00e6c7361acd686b4d9a386cd963c6a6b390dac36b446f4370d9cb1cd39a0d9b1b3c721b58371d8dc46ec3cc6b81ab4d9672c1cb34d966cb0d80e71b86b4d9a86b4d9b0e1ccd8d9e36435ad0d5ad1878e366c6cf1a0d9b1cd86ad683761d387376072cd4d9a6cb06ace58f1c9b2c3681cb3535ad169b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x73743c3cf0f06e33c9ad9a686d6359b06ec3a6c06b761d361cdc0dd1b873c1ad358d9a39b1ac074dcdc3c0de3c1ce366c73403e31cb7661d35a1e3701bc6e1b839e1c74d8d9a399b01bb8c3b1ae6c734074dccc3b1ad83746e0e69a6b1acd1b3361ad358d9a0e666c6cd1acd86cd8d9a1acd3663669b0369ac6cd1cd361b34d8d9b06cd36366c3669a839e1c734d6366c1cd36366c366c6c86cd8e68d99a36669b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b9e87839c67c635b2d0dac6b3437474d6035bb0e9b0e6c1ba39c39c359b1b34734d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e33a6e6ec1b81dc63c674da39b0dc7301ba39e71c03771c1d35ba39c39c078df181cf43c3c6c9ace474d8e683b1a9e391b8e686b4d6683747361e361ab358d9a6c1ab358e66c36b40d6e398e7078d8dc359b1b341b8cd9b1b30d9a6c9ab00f1bcc1b86b71b1ce0f1b1b86cd36366c0dc66cd8d9a1b36398d583cc6b66686d6359a079c783719cd36366835b363986cd8e63560e9b96876366839a6c6cd86b4d46cd35361ab363661b334d8d9a359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1bcc39b9ba1e039ba0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x72ddc7074d6e8e79c7039e8078df180
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x733639b0d9b1b30d9a6c9ab0d99a9b1b343999ac6b346ccd83566c6c9acd1acd8d9a0d59b1b26b346b3636686b4d66c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x78ce6d61d8d686e8dc0dd874d6878dc1acd8d98d668d9b1b340e6e1b86cd8d9a39a6c1cd8d9a399b0d66c6cd03ce386e339a6c6cd81ad9b1cd0e6c731b2d0359b1b31acd1acd8d9a1ad359b06b34d66c361b34d8d9b0d5a8d66a70734d8d9b0d9a6c8d9a6c9ab0d99a6c6cd0366c6cc6b347363661acd359b06b35359b0da1acd8d9a35a6a35a6a70734d8d9b0d9a6a3669a9ab0d969b1b341b2ce58d59c726ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x734d68d9b0d5ad0d66b470d66c6cd1b46d239b1cc6cd351b34d4d86acd8d98359a6cb35839669b2cd61b0d66c6a6b346b363586ad6686b4d668e0d6c6cd1acd873636686b34d63669b06b34d63666c35a6cd06cd36366c3669a8d9a6a6c0e59a6b35a38e4d960da59cb1ad3668e3935968750
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4e59a8e3935ad19a36b45a6cb1cd398d8d93599a1b5a1ad68c72cd35a6b0d8da4359ad0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1acd5a38e4dac58da59cb1ad3668e393599a1b586d626ad3566b0d8d90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7a3771c0e7a0d73639b073639c36a1cd8f0d69b360d69b361c1dc70f19ad366835b34d1cd34d580f38dc1b8f0dac1e335a6cd83669cd86c1e635b34e683734c7333581b58b3658d69cd1b1b26accd03c9ad9b1cd06e663999ab06ec3a6d06cd8e68d6a356a63566c6c8d66c6cd1acd81cd8e6359a8d669c3566c6a35b1b31acd839669ab3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1bb3c0ee3c1e38d66b40de61e635cd8e6c0369b871b26ad68ce478e356b4359b46366c7361b51b520d9c6c6c9ad39a38e46cd9b4369cd1c39b1b86d61b5a21ad39668399b3639b073639b0dac1cd8e6e0d69b35835a6cd61b06e6c6e0e71e1ad366c0f19cd36366c1ccd8e6c359ac06d4b39635a6cd61c6c9ab5a33906d62cd963669b361b1b26b36638e436b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1add1cf3c3c073d03d1be307386b7473a1cf03c6e1b86b4d6366c39b1ac0dc67363668d9b073636366c359b1b340f8c6b66c73606e6c6c39c71ab00e719e635b3639b0373638738e36668379874db01d37363703b8c78cd5837473a0d9b1ce1b34d91b34d4d586cb4d8d9a1ccd63668d99b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b3639c35a6cd0d69b3470d9a6c9ac6acc3c66cb46acd86b34d60e59a9b334d60d9672c6ccd3586d0d9a6a6cd1b363586b4d6686b4d66c383b1b31acd873639a1b34d6359b06cd358d66c35a6cd06b363668d9a6a3669a9ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x78ce9b9b1b81dc63c66cd3506e8e76039e71c1e4d6cd341e3760738f0d69b3435a6cd1b0d9a69ab1ab3835ab1acd86cd3580f1bb07386b65a359b0d669ac3b1ac6cd81b58d66c35a6b0e9b1cd83669a9b346cd8d60373d0f0738e3a6b1b361b8d81adc7347360dc6c7386b3636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1cf38e0e9add1ceb073d00f1be3039e87879e1c3c6734e68d9b035b8d8e6c1cd8e70d9b1b340e9b9b1c1e6396ac0798d6ce68e6c0dcd8f0738e366c6cc0ddc61d35ac0d9cd1cd86b4d9a1ad3668e1b36366363598738e3666a36669b0d59b1b301be30e9ad60f1ba0e71c6cd351b34d4d61ab363661b63668d66c0e66ccd1b334d86b363661d8d9a359b06b34d4d9a359b1ac06b746e873c0f1ba1b86b6366359b0e6c7340dc673639a366c1cd8e68d9b0d99b1b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrlr
