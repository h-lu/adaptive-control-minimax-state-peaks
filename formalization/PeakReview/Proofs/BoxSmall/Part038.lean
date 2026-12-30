module

public import PeakReview.Proofs.BoxSmall.Part037

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7888 leaves, numbered 293600 through 301487 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1cce4e5c8e6731cce60ece1d9c1dd3a19b0ee9d0cd80e74e8e9d035a6b47339399c87366b4d6838db561c39b5a6b41c6db0e0d9ad35a1ad35a3cc7981b1b56a35a6b472e4e5c8361b35a6b435a6b4798f20d8dab1ad35a397272d06c06d9ad35a0397272e473398e67307670ece0ee9d0cd8774e866c073a5d3a06b4d68e67273390e6e9d071b6c31cdd30e36d861b35a6b435a6b47935a0d8db1ad35a3969cb41b0d9ad35a1ad35a35a6b41b1b635a6b472d396836036cd69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6ad4d69ad0d9b31b3661acd98d66cc0dc366b4d6872e4e5c8dc66cc6e336606e0d5a9ad35a1b398d9cc359b31acd981b86b56a397272e46e33663666cc0dc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ad68d69cb436b4d68e5a6b41c6d9ad35a0e1b5a6a6b4d6838db35a6b41c1b6a399c9cce46ccf18d99e30370e72d3968e6731cce607836c7339399c8d99e31b33981b873969cb473398e6730380dab535a6b40e6c6dab50e3c636d871e30dab5a35a72d071e6c386d69a9cb4d438dad8701b66b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6d4d5a8dad35a3969cb41c6d9ab50e1b5a6b472d396838db35a6b41c1b399cc7339873398e678c0dd0dab968e66c7336078371cce6399cc36678c6ccf181b86e5a72e473398e67303c036ad4d69ad036770e398ed871d8c3b361c76386da9b2d438ec701b66b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b6399cc733986db0cf18db619e30370e72e4e5a399cc733981e0dab1cce4e67236d8678c6ec33c606e1ce5a72d1cce6399cc0e0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b935c8e6731cce60ecc7661e66c3ccd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7d3a3a743361e9d1d3a19b07a74568f4e8ad0674e8ec760c3e974e866c3ba743360f4e8b361e9d166c0ce9d1e63c860f5a3ad0eb475a0ceb1d61d63ac187ad1d6875a3ad06758eb0eb1d60c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x74e8e9d0ec76136366b4d686cce6366730d99b74c386ccdb61c06db03a7474d68763b09b1b35a6b4399cc733986ccdb1c3666d8e036d80e9d1d8ec19b1cb4e5a399cc73398359ce9d1d3a0e1ace74e8e9d0706b4e6763b0ec7606c35a6cdd0ec761d8ec0d80e6b4d68d69ad01d3a3b1d83363969cb473398e67306b39d3a3a741c359ce9d1d3a0e0d69ad69ad0ec761d8ec0d86b4dad35a1d8e8ec7606c06d69ad1ad35a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6d58d69ad1b339366720
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ba33718dc66e30e6ad4d69ad071b66ad4387356a6b4d6838dad870366b4d686c6c6d58d59ab0d86ba6336369b46c1d35a3b1d8336356a6cd351b2ce7186e0e99d899b1ad8d68dc036ad46b4d68d69ad0399cc73361b68e36636673073638d9c3671b0da6d1b86cd86cd8ec07366b4d680dc66cc6e33661b566ac38db1c36d1c6ce06ccd8dc6c366c6ce0d99b1b34d86b635b01b635a6b46b4d681ccd364d99b1b235c71c9ad8e390e6cd69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ad35a399c9cce43666cc6ccd9873638db618e71c6d8c0db60d69ad1cb4e5a1ccd3968d99b31b33606e0d69ad1cce4e6721b33663666c399c6cc6ce36606db06acd5a8d5a9b3390dc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ba33c63719e30dad3535a6b41c6d9ad35a0e1b56a6b4d6838db356a1c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b74e838db56a1c36e9d071b6c3839d3a3a741c735a6b472e4e5c83873a7474e838e6b4d68e5c9cb90703d15a733939723666cc6cce60ecc7661d63b3039c1d3a2b4e5c9ae46cce6399cc1d98ecc3b31d981ce06b4d66e386b37186b39a70d6734e075a3ad0ec75a06d69d0e9d1d3a035a6b366359b30d66d386b36703ad1d61d68eb40dd3a1d3a3a7400d9ad35a1ae4d72359b31acd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b56a3969ad1b339366720
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6cce6399cc36d5a871ba31b6ac38dc60db1ab356a1c736386d8d6c38d9c1ad353969a8e669b26ccd8d90dc35a6b61b0d9ab1b3961b86cd8d80db1ab35a6b40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6db0cdc636d866e30e6b4d68d69ad071b66b4d6838735a6b46b4d6838db35a6b41c0d9ad35a1d3a3d06c6cd69ad0d69ad1ae4d720d86cd69ad0e9d1d3a0d8d6ad46b4d4d69ad06c1d3a3b31d9833635a6b46cce4d99c86ccd98d66cc359b31acd981b60e9d1d98eb066c6b4d68d99c9ccd0d66c6cd86b358d9b03700dab51ad35a35a6b40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b8ce6366730db35a6a1c6db0c6dab50e36d860dab1ad35a3969cb41b1cd9ad350e1b635a6b472d35a0d8e6cd58706b4d68e5c9cb90d99cc6cce61b6c33718db619b30370d5a9ad35a1cb4d4d99b1b33606e0d69ad1cb939686cce4d99a3719b31b33606e1ab356a3566cb90d80db1ab535a6b40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6db0e3718db619b8c39ad35a35c9ad071cd5a9ad35a0e1cd69ad1ad35a0e36acd69ad0703a746b4d6874e89b1b35a6b435a6b47339399c8361d335a6b43a744d8d9ad35a1ad35a397272e41b074e8eb1d60cd8e5a72d1b33663666cc1b33663666cc359b8e1acdc701b60e9d1d63ac19b1cb4e5a366731b33983666cc6ccd986b366359b3036c035ab51ad35a35c9ae40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1cb4e5a399cc733983666e31b33661b374e838e6cd69a870e6e9d071cdab50e036d835a6b472e4e5c86cce63667236d866e31b6c337181b83969cb473398e6721b33663666cc39b1c736ad43873638db61c06db06b4d68e5a72d0d99c9b3391ba33718dc66cc0dc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b6c33c636d8678c36b4d68e5a72d071b66b4d68386d69ad1cb4d6838db35a6b41c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6dd3a0e36b56a1c36e9d071b6ad43839d3a3a741c735a6b47339399c83873a7474e838e6b4d68e672733907035a7339399c8d66cc6ccd983b31d98758eb039b06b4e67273391b33663666cc1d98ecc3ac7581ce06b4d66e386b371c1ace66c359ce9d136075a3ad09b35a6b43a74435a6b371c359b8e0d673a5386b39a703ad1d684d6b4d6874e880d9ad35a1ae4d72359b31acd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllr
