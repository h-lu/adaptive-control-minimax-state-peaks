module

public import PeakReview.Proofs.BoxSmall.Part069

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7992 leaves, numbered 541885 through 549876 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllrrrrllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b35a6b0e71ce1b8dc371e036d5a836d1b3c71ce06e0d9acd872cdc71e381b6c1d6372e4370397272e478ce6399cc1ce370d9e0d9b86ce0d69ad358738e4e7873c06d5a9ad35a06d68d738e7036b5a6a06b59b0e59ce39c0db35a6b40eb1e5c86dab00735a6b472e4e5c81ab5356a3671b86e37078f2c36d8371e0e71b86ce036ad4d69ad01cb4e5a399cc7339836786b86ce3706d68dce30db35a740e746db03a71b686cdc036b4d68e5a72d0356a72d351b8e3c6366c7878e06d9ad35a00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ccd399c8f19cc78ce60
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.l.l pass_llrlllllrrrlrllrllrrrrllrllll pass_llrlllllrrrlrllrllrrrrllrlllr

theorem pass_llrlllllrrrlrllrllrrrrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e2dc783c5bb0e0dcc761d8ec1b39c727c38f1e072cec761d8e80d6b63738e40d9cb3c7878e0dd38e41bcb1d00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.l pass_llrlllllrrrlrllrllrrrrllrlll pass_llrlllllrrrlrllrllrrrrllrllr

theorem pass_llrlllllrrrlrllrllrrrrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x78ce63c6730db741c76c386dad3a0e3b61c0e9ad1d3a1f09b46b358e5c9cb4371e1b386b8d9c35c6b80dab535a6b406b4da3a743c784da366c72d35a1ce39c35c6e1b8dc06d9ad35a01d8ec3b1d8336399cc733986ccf18d99b8c1ad399b0d69b360f38e9d0cd8799d3866c06d35a6b4798f300ec761d8ec19b1cce6399c8d99e31b33c60d69b361acd9b0773866c3ccd80e6b4d68f31e400
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x76cdc83760edce3906f40f71f01cf381dce39c39c7380dd9b900ef1e0c6f2e4707e263d307c7a1e3d063d8f0ec70ec6f81d8db80e747387b0f600fa3c3d1e831ec71ce1d8ec3b1d81cbd1e800
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.r pass_llrlllllrrrlrllrllrrrrllrlrl pass_llrlllllrrrlrllrllrrrrllrlrr

theorem pass_llrlllllrrrlrllrllrrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l pass_llrlllllrrrlrllrllrrrrllrll pass_llrlllllrrrlrllrllrrrrllrlr

theorem pass_llrlllllrrrlrllrllrrrrllrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x72d3968e66c73360eb1b9c721b6c1ce8f074f2c36d8371e06ad4d96cd0e7873c1acd6c366b6036b4d68d69ad0371ce39c371b86e3c06d9ad35a0366c6cd35a1ce39c366e1b3701b5a6a6b4d681b36a39726e3c3c7036cd69ad0039ad35a399c9cce40d9b1b38e70d9c6e0db3c71ce06dab06dcb43706cdce390db60dd1b806d69ad1cb4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1b2d4d96cc3672ce71ce06db06dce390dc1b636738e7036d839e58781b8d9b86cdc1b39c367380dad35a35a6b40e6e38dc7839c7873c3701b56a6b4d680d9b646cdc366e0d9b361acd9b01b5a6b46b4d681b3c71e3873c370de1b80db35a6b400e72d3968e67273390371e8f0e70dc71ce0ee4e5c86dab50763b06e5c9b8e3c7036d5a83b61da01b5a6b472d39680
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.l.l pass_llrlllllrrrlrllrllrrrrllrrlllll pass_llrlllllrrrlrllrllrrrrllrrllllr

theorem pass_llrlllllrrrlrllrllrrrrllrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b36a371b86e386e38d9c3671b380db35a6b40d9ce39c39c6e1b8dc06db035a6ad686e38f1c3671b86ce3701b66b4d41b8e5c9b8f0dc7036d80
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.l pass_llrlllllrrrlrllrllrrrrllrrllll pass_llrlllllrrrlrllrllrrrrllrrlllr

theorem pass_llrlllllrrrlrllrllrrrrllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6cb99a399c73360
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l pass_llrlllllrrrlrllrllrrrrllrrlll pass_llrlllllrrrlrllrllrrrrllrrllr

theorem pass_llrlllllrrrlrllrllrrrrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6e4dc8db8f2c1b706f2c743b0739c7638ec70dbe3c06f606d9c36e00e6e67278e3c7803672f13788e9c7386ec63cc374c7601cd9b3c71d3800
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l pass_llrlllllrrrlrllrllrrrrllrrll pass_llrlllllrrrlrllrllrrrrllrrlr

theorem pass_llrlllllrrrlrllrllrrrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1e3398f19cc3b1c78e1b638ec703a7474e866c6b4d68e5a72e4359b386e3706b3670d66ce036b4d68d69ad01d3a3a7433635a6b472e4e5c86e370dc6e0d66ce1acd9c06d69a9ad35a01d8ec2b4d9cc733986ce6399cc1d99b0d69bc3360eccd87666c06e3a6b4798f300ec76166c73398e6730e6731ccf1835a6e70cd86b4f271b07a7474e866c3d38e9d0cd80db1ad35a3cc79800
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6ec3c37987b0371e1bb0f603e3c3c7831b39672f1c1b9c7380778f0635ae71ce0f8c07e14d72f1c397383d874ec1db0eb600f8f0b1adc786e3c1b8f0f1bb01d3a3a743b98773000
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.r pass_llrlllllrrrlrllrllrrrrllrrrl pass_llrlllllrrrlrllrllrrrrllrrrr

theorem pass_llrlllllrrrlrllrllrrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r pass_llrlllllrrrlrllrllrrrrllrrl pass_llrlllllrrrlrllrllrrrrllrrr

theorem pass_llrlllllrrrlrllrllrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r pass_llrlllllrrrlrllrllrrrrllrl pass_llrlllllrrrlrllrllrrrrllrr

theorem pass_llrlllllrrrlrllrllrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l pass_llrlllllrrrlrllrllrrrrlll pass_llrlllllrrrlrllrllrrrrllr

theorem pass_llrlllllrrrlrllrllrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x763b0dc3b1dc1cf03b1e6c1bc1d8db35c839d80
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l pass_llrlllllrrrlrllrllrrrrll pass_llrlllllrrrlrllrllrrrrlr

theorem pass_llrlllllrrrlrllrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6bc4e5e383a767074f381d3b360dd980
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r pass_llrlllllrrrlrllrllrrrrl pass_llrlllllrrrlrllrllrrrrr

theorem pass_llrlllllrrrlrllrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r pass_llrlllllrrrlrllrllrrrl pass_llrlllllrrrlrllrllrrrr

theorem pass_llrlllllrrrlrllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r pass_llrlllllrrrlrllrllrrl pass_llrlllllrrrlrllrllrrr

theorem pass_llrlllllrrrlrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r pass_llrlllllrrrlrllrllrl pass_llrlllllrrrlrllrllrr

theorem pass_llrlllllrrrlrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l pass_llrlllllrrrlrllrlll pass_llrlllllrrrlrllrllr

theorem pass_llrlllllrrrlrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b638e4
  decide +kernel

theorem pass_llrlllllrrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l pass_llrlllllrrrlrllrll pass_llrlllllrrrlrllrlr

theorem pass_llrlllllrrrlrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1d68f42
  decide +kernel

theorem pass_llrlllllrrrlrllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x77743b78f0828ebd35d8ec21e9aec761050
  decide +kernel

theorem pass_llrlllllrrrlrllrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1eb475a1d68eb418d99bc5368dce39c39c73c06d5a9ad35a03669b46ce787873c3c0dab35a6b4036731b9c73c1ce39c0d9b398d9cc36731b39806ccd98d9cf0f839e1e06cd9cc73391b398d9cc00d69d3b0e760f61ec0f47a1366cc6cd987663b3075a3ad086b4f617a269b398d9cc3b31d983ad1d6107d1e87a3d06758eb0eb475a0c3e8b33ac75875a3ad0600
  decide +kernel

theorem pass_llrlllllrrrlrllrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6bb475a1da3b418f1c78f06c6cd8f386d9b5037c26d1e5c9b90dab5356b4039b1d8db64e71b3806cd8ecd87366c6cd86cd8d9cc00fc3d83e1f033cc7661e70ece061ad39d874ec1ec3d81e3d09b366366cc3b3876703b1d6841f1e1e3c19d8eb0ed1d6830f8f43c7833ac75875a3ad0600
  decide +kernel

theorem pass_llrlllllrrrlrllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r.r pass_llrlllllrrrlrllrrlrrl pass_llrlllllrrrlrllrrlrrr

theorem pass_llrlllllrrrlrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r pass_llrlllllrrrlrllrrlrl pass_llrlllllrrrlrllrrlrr

theorem pass_llrlllllrrrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l pass_llrlllllrrrlrllrrll pass_llrlllllrrrlrllrrlr

theorem pass_llrlllllrrrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6a
  decide +kernel

theorem pass_llrlllllrrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r pass_llrlllllrrrlrllrrl pass_llrlllllrrrlrllrrr

theorem pass_llrlllllrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r pass_llrlllllrrrlrllrl pass_llrlllllrrrlrllrr

theorem pass_llrlllllrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l pass_llrlllllrrrlrlll pass_llrlllllrrrlrllr

theorem pass_llrlllllrrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ace783a366b99a35d8e3906ba741ae9d0db06e718e8e71b1b386e8e39c3671ce06e7436c36c760e99acd69a8e71c9b8dc371c06cda6b9606cda6b960d6c03a71cb39c6723b166b62c0e9c72cd9c71c8ec59adc2c1b369b01e98e8e98d74e8e935ae9d1ce0c7a61e63a0e1add2c61add298e80
  decide +kernel

theorem pass_llrlllllrrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6b3b370e70e73873c0e9b61cec1e8f407339c72738d8d9c1d8e393731d86d8ec01e719ce3c1ce33d1e0366b99c8d5d8e3901ee1f07a3d063666ce3670e71ce0d9b1b368f06b6371c0d6e4c6cdac6b9c607637381d3666b4d635c9ad0ec78763b00e9ad66d361e2f1003f0f0f1e0c6bc6c73878d70f1e0763b0ec760e9d69874ec0074d6ba74630e9d83f47a1d68f4187b9300
  decide +kernel

theorem pass_llrlllllrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l pass_llrlllllrrrlrlrll pass_llrlllllrrrlrlrlr

theorem pass_llrlllllrrrlrlrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ccee9c7231e61e98e86bb1d874e86b535ad9b0c35a6b6981f4435d38e4d7631d8798e83d2c0d74e8e93a761d3b031ad763a3a4606ba747035d2d35ba71c8c7a61e98c3a0
  decide +kernel

theorem pass_llrlllllrrrlrlrrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x733d31d1d8e86bb1d1d386b6b1c3730d7631d81ba71d20d6cec7474e0e0d72cf31d8763a0e86b74b9181ae9d1d20
  decide +kernel

theorem pass_llrlllllrrrlrlrrllllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1d3a3a4e9e61d3a0
  decide +kernel

theorem pass_llrlllllrrrlrlrrllllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6ba7474e1b63cc3b1d81c35aec71d383835cb3b1d8763a0e1f2c60de8c66b4d6cd9b0e0d6c6b5b3460d69bd1e8335a6b4798f21e3c21ad3e319ad35a35c9ad0de3c00f47a1e8f4074cd6d6387986ba63b06e5c8cd66b1cb9396872e4d9c6ce0399acd69ac3733903a66cd3969ad0d9ce39c06b5acd1d8074ba4fc4c798798e807335cc6b6b186b98f306b4e66b3635a6b4378f00d6a6cd9a6b4d68701e8bd1e80d9e63b0ec74366b359ac372e41adac706b5b3474374c0d74e8e900
  decide +kernel

theorem pass_llrlllllrrrlrlrrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r.r.l pass_llrlllllrrrlrlrrllllrrll pass_llrlllllrrrlrlrrllllrrlr

theorem pass_llrlllllrrrlrlrrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1d8c
  decide +kernel

theorem pass_llrlllllrrrlrlrrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r.r pass_llrlllllrrrlrlrrllllrrl pass_llrlllllrrrlrlrrllllrrr

theorem pass_llrlllllrrrlrlrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r pass_llrlllllrrrlrlrrllllrl pass_llrlllllrrrlrlrrllllrr

theorem pass_llrlllllrrrlrlrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l pass_llrlllllrrrlrlrrlllll pass_llrlllllrrrlrlrrllllr

theorem pass_llrlllllrrrlrlrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6ba59e98e8f31d07435ba58c35ae99d231e60
  decide +kernel

theorem pass_llrlllllrrrlrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l pass_llrlllllrrrlrlrrllll pass_llrlllllrrrlrlrrlllr
