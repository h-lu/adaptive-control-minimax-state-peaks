module

public import PeakReview.Proofs.BoxHigh.Part070

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7751 leaves, numbered 549376 through 557126 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6f0f0ec6c9ae391d3c3b61ae20e99e3646ec3b873381ad3966a0dd7079c39c6d06f30ec6b69cd01ad8b4d9639c6c6d26b4e68e390738ce4db1635b46d89b4dc38d90d6b40e66ee0f3873360dd1d3b4d806ec3a76839bce036669b4b1ada3693671c72078ddc780e6e835b39a1b4e638736370dac36b44771b8371e1b5a0f19ad366c1b34e6c3603b3706cf0e1e38d5ad0d66d187c6399ab6835cd8e61cd8d8da81cb3535ad169b4b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6e3c3cc6b61ad9b4369b1c1cecd83b8f078e36b00e9da1d9c39c706f383cc6cd5b406d2ce58d9c71c9b5a2c0ddc781f1c399b34e6c06f30e9b9b1b80738dc36a36b44d69b361c6c8f1c6b4d9b06cd39b0d873639c356b4359b346078e35ad0d5b4639b1cd86d1b5235cd39b0736370da1ce3c35a6cd0d69b361c0d69b2ce580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7375c0e6f3035c726e2c770dc4e71b1b20f1b26e3391d8d98d6d1b486ad5a0f38733686cd69cd0da7361c1d36d3983cd8dc1b8f0d6b406cb3963673471c9b58b06d2ce58d9b871c9ab5a33436a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1d3cde60dc0ef43706e3c3a6b6c1da6e0d9e1b06ecf03e3873359b400df1c1f18e66f30ec6b9b1ce039bb8c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6e59a8b4d4d6c669b52c6e3c368da935a7361c721b5a1ab5a31cb34d6b4669b4b0e3a438
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1aba55ad39a38e4dad1685d49d528
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cdd8370ecf078e3a8733cd0d5cd84798d6d39b035cd8e70736370d5ad00f31ad6d06b9a7360e69b86d073ccdc0ee3c1e38d69b3406d8b394e69ce1b1b26b35a38e40e9e69b81e66e0dc786b6681be383e3873371e351e8de006b9b0ba93a94de1e1ad399b06cd8d9b43a86cda3761d8d703ca8d56ace5841b8dc35b3435a6cd1c3669b39a1c75a23c71b36367341b3639b0dad078d8e6ec0e59a6cd960d9a9b4d961b035b58b3940
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f0e639bb80d5b8e93960d5c9ca75c39c70e71d46da21d4372729dc399d0d9d1b9a21d46dcd169a88
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrlrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x778783c71b363678e40f1c6cd8dd8763581bc3c6a3d1bb40d5b2ce580f31ccde1d34737601af46eb81cde6039bce073d076364d9c71c8f3873387336c36d100d67336867527952c6e3b1b23761d3c0d69b2ce5839669ab3961c3671c9ad8b475b0d718e71b1b521d686ad6688366c6ce6a1ad686ad68c72cd4e726cb0e8ea47370e6ec0d66a6d36583672c78e4d586d0ec6c9cce391d8d70eb61ad8c1ad396686b4d9672c381ab659ca0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b3d1d3cd8dc0737c6039be381cdd06da738399b86c371e1acd686b4d9a383b8f078e359b341ccd9b1cd839b1cd86d600e6e87877878371c6cd8d9b0399b39a3c6c1b8e68e6c35a6b3603a6b66c7381e71c3719b34d901f18e66cd8e6c0d78d8e707370dc3669b36039e71e0798d6cd340d9b1b39a1b586d689acd366c36364736370d5a6cd0d9a6cd1b0d9a726ac6ace00f3c386e33a6b9b1ce079c783719ad3506f8c3a6d806b79874dac1cdd03d1bb073c1ad58d59b0d669ac3b1ac6b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1e8dde1c0e7a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6b79874d73771839e01e37980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f1c399be383e38733798798d6da07a3767800dd874f379837800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x78e3a766c1dc783c71b581be383cc6cd69cd80379c1f1c399ada06ec3a79a6e01b38e3936b458e66d86da2734e6c363640de61d8d73639b01cddc78078e35a6cd83669cd86c39b1cd86ad686b35a3835cd8e6c1cd8dc359ad073c370d9cb1e34d8366b1b39a1b501ae69cd839b1ce1b439b1b86b4d9a1ad3668e0f38dc1b8f0d69b341e38d9b1b39a0d9b1ce61ad680d9672c6b4d9a38e4dac580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x73798370f86e26e2e4798d9b0d6b686cd8e03b86cc6b68da474ed0ecd86cf0e06ad9672c0ec6b7341db0d9e1c1bb8f03e38733669b3601d2ae71b8751b589ab668b906cd8ce4ea58f1c6b5a1ab68c6cd39b0e3690ea0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6ef0f03b8f078e376781dc783c71ab5a06f30f31ae6c736003798798d7a3771e039bcc00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6e3c3b1ae6f81cde601e6f06f40e7a1b87c364d9748e9b5ce075b8371e1d401bb8f03e3878e3771e07c70e66cd8e7301bcc3a6e6e1cf4000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x79bcc1b837a1e1f1c399b368f1b035e8e7839bb80737839e83672c78e4d9680e9e6f06f4079e86e0dc78763536c6d23761d9c39c7000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ccddc781f18d6e39a3c6c06e8ddc60379874de370dc073741e3399b1b39a0d9b46ce61ab5a0dc7387386b35366c1acd6366c368378d8dc1ce3c366c6cd078cd9a6a3669a6b00e6e8786f1b1b839c786cd8d9a0e66cd351b34d3560e9ad587636681dc6399b36366835cd34734cd5839d61d8d68366c6cd1acd46b35386acd3586b36366359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d3cde0dc0ef0e1b8ce66c6e39a037c61d37370dc039b1cdc1da6a1abc6a6ae431ab99b0cea91b8ce9ae1cd1b8e6c0dd873586e37072cd35a6b0371b1ce1acb6686cd36366c3a80dc7878e4d639c78d9074cf1c8de1d8d4356b341bc39a3d1b8356ad350d966a6d353668706b761d361cdc0f46e1cf06acd639a6b039e1c734d6366c1cd36366c35a6cc0752b3659ac6cd358746d49ab662e40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cf4370f8e1e38d9a6cd81ccd9a78d839b1cde0766a0798d73639b80f3760e781cf4370da6cb1d3539a00f31ae6c73606e6c73c0e71b86cd366c06ee3c0ee3c1e3367391b8e9a01b3639b0ea36b1356ce5867239b1b86b4d9a86b4d9b0e1e34d8d9d350d6b4356ad180
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlllllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlllllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrllllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6ee3c0f8c7337c70798d6ec3a6e0e6e01e8ddc600dd1cf3c380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b8ce9b9be381cf4079ba1e0dc71e6366cd39b035cd39c1cd8dc3b4d039e78781f18d6cd8e6c006ee30e9af46ee3073c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlllr
