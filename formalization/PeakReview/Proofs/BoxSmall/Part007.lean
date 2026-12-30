module

public import PeakReview.Proofs.BoxSmall.Part006

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7611 leaves, numbered 53786 through 61396 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrllllrlrlrrrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6b4d68d726b90e9d13635a6b472d39686cce4e5c8d99b31b336606e0d69ad1ad35a1d3a26c6ad4d69ad0e5a6b46ccd98d99b30360ecc7661d63ac19cc6cce6366730dc71bb0c6e38dc60d99ce386cce6706b4d9ad35a1d2c6c35a6ba633603a6cd69ad01d98ecc3ac7583398e67273391b8cdc63666e306ccd98d66cc35a6ccd86b366c0736b4e8035a6b366359b30ecc7660eb1d84e686b4d66cc6cd61d63b069cc1eb475a1d68eb419d3a3a7430f5a3c3d133a5d3a180
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.l.l pass_llrlllllrrrllllrlrlrrrrrllll pass_llrlllllrrrllllrlrlrrrrrlllr

theorem pass_llrlllllrrrllllrlrlrrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x75a3ad0ae9d14
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.l pass_llrlllllrrrllllrlrlrrrrrlll pass_llrlllllrrrllllrlrlrrrrrllr

theorem pass_llrlllllrrrllllrlrlrrrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4d68d99c9b3390d66cc6b661d98ecc0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad359b386b3661d99b0f336075a3ad09ba743a74435a6b366359b30f3361d9c0eb1d613749a0f5a3ad0eb475a0ce9d1d3a187ad1d6875a3ad0674e8e9d0c0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrrrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1d98ecc3ac7583398d99b31b33661b74e838db56a1c36e9d071b6ac381cce36c74ce9d070d9c6d8dd3a0e0d69ad35a35a6b43a74763a0d86b4d69ad1ad35a1d3a3a741b01b63566b4d680ecc7661d63ac19cc6cce6366730db1c6db0c6e38db61836674dd3a0e1b339ba4706b4d69a9ad35a1d3a3a741b0d69b35a6b43a7474e836036c6cd69ad00
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrrrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ad35a35cc6b983ac7584d8d69ad1cb939721b33663666cc3666e31b337181b835a6b46b98d730758e89b1ad35a397272d0d99c9b3391b33663666cc0dc0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.r.r pass_llrlllllrrrllllrlrlrrrrrlrlrrl pass_llrlllllrrrllllrlrlrrrrrlrlrrr

theorem pass_llrlllllrrrllllrlrlrrrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.r pass_llrlllllrrrllllrlrlrrrrrlrlrl pass_llrlllllrrrllllrlrlrrrrrlrlrr

theorem pass_llrlllllrrrllllrlrlrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l pass_llrlllllrrrllllrlrlrrrrrlrll pass_llrlllllrrrllllrlrlrrrrrlrlr

theorem pass_llrlllllrrrllllrlrlrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x75a3ad0ae9d14
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r pass_llrlllllrrrllllrlrlrrrrrlrl pass_llrlllllrrrllllrlrlrrrrrlrr

theorem pass_llrlllllrrrllllrlrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l pass_llrlllllrrrllllrlrlrrrrrll pass_llrlllllrrrllllrlrlrrrrrlr

theorem pass_llrlllllrrrllllrlrlrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d9c3b30ead1d683374e8639b61c6e31b6337186cd69a8d69ad1d3a0d8db1ab535a6b41c36ac74e8e9d06c7366b4d68381d3a3a74336366b4d686b366c1b0dd266c6d58db30d83a74569ad35a3666cc72e43ac758758eb0361d3a2b4d69ad1ae4d6874e3b11b01b56a35a6b46b4d680
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7670ece0eb475683374e8639b35a6b41c6dab0c7366b4e838db6186ad4d69ad0e9d1d3a0d8dab51ad35a397272d06c366b4d686b4d68e9d06c6d58d69ad1cb4e5a0e074e8e9d0cd8d69ad1ad35a1ad358d66b1acd606c3a7474e866c6ad4d69ad0d9b1acd635b0360d69b33936672359b31b33660ecc7661d63ac0e6c1d3a2b4d99c9cb91b33663666cc1d98eb0eb1d606e01b35a6a35a6b46b935c80
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.r pass_llrlllllrrrllllrlrlrrrrrrl pass_llrlllllrrrllllrlrlrrrrrrr

theorem pass_llrlllllrrrllllrlrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r pass_llrlllllrrrllllrlrlrrrrrl pass_llrlllllrrrllllrlrlrrrrrr

theorem pass_llrlllllrrrllllrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r pass_llrlllllrrrllllrlrlrrrrl pass_llrlllllrrrllllrlrlrrrrr

theorem pass_llrlllllrrrllllrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r pass_llrlllllrrrllllrlrlrrrl pass_llrlllllrrrllllrlrlrrrr

theorem pass_llrlllllrrrllllrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r pass_llrlllllrrrllllrlrlrrl pass_llrlllllrrrllllrlrlrrr

theorem pass_llrlllllrrrllllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r pass_llrlllllrrrllllrlrlrl pass_llrlllllrrrllllrlrlrr

theorem pass_llrlllllrrrllllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l pass_llrlllllrrrllllrlrll pass_llrlllllrrrllllrlrlr

theorem pass_llrlllllrrrllllrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ccd8f19b0e71c738d835a6b472d3968735668e3670da71b0d9a9b1ae1ae381b66b4d681b363659cb0db606acd58dc5c9cb0db3560d9a6d81b2d93963a78724d9ad35a30d9ac736683669a9b4d591ad80f1cb4e5a399c9cce40
  decide +kernel

theorem pass_llrlllllrrrllllrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6d9b0e3b18db36b41c76c30e71d3874e3a7036731b398763b07563ab09ba74472e4e5c8e6731cce60d9ae4d723a741b1b3969cb46cd364386cd69ad18e39ab3658706acd5969b0d66ab6036b4d68d69ad01b398d9cc3b1d83ac7584dd3a2397272d1cce6359b06ce94e36c70d671ae0e6b4781cd69ad1ad35a01d9b1b3615a3cd8f0ad40dab5a1cce4e6723b1d80
  decide +kernel

theorem pass_llrlllllrrrllllrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.l pass_llrlllllrrrllllrlrrlll pass_llrlllllrrrllllrlrrllr

theorem pass_llrlllllrrrllllrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ce5a72d1cce4e6720
  decide +kernel

theorem pass_llrlllllrrrllllrlrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b38da6c77263a1bc53636cb31b60763b039ad35a3a740d9d8f0dc3b1e1b8371c6e381b5a6b46b4e5a0396c9b1acd8da9b4356c6b60f11cd69ad1d3a06cdc71c9cb0e6b4d4d69a80
  decide +kernel

theorem pass_llrlllllrrrllllrlrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6ad4da8e6b4d68e5c9cb9071b5a6b46b4d6838735a6b472e4e5c838dad35a35a6b41c1b399c9cce46cd8d9cc0e36ae5a365b21c367339399c8d9cc6ce6071b969a9b34d90e036ad4d69ad036766c38ec636cd871d30f31c73875a38e701b6c0d5ad1ab51cd69ad1cb9396838dab53561c39ad353969a871b5a38371ccd399a366c721c6b566c386d365c9a38d6c701b56a6b4d681b336c71cc6cce1b4e36371836d80
  decide +kernel

theorem pass_llrlllllrrrllllrlrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.l.r.l pass_llrlllllrrrllllrlrrlrlrll pass_llrlllllrrrllllrlrrlrlrlr

theorem pass_llrlllllrrrllllrlrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ccb99b0d96e30
  decide +kernel

theorem pass_llrlllllrrrllllrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.l.r pass_llrlllllrrrllllrlrrlrlrl pass_llrlllllrrrllllrlrrlrlrr

theorem pass_llrlllllrrrllllrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.l pass_llrlllllrrrllllrlrrlrll pass_llrlllllrrrllllrlrrlrlr

theorem pass_llrlllllrrrllllrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6d8e67273391d8ec0
  decide +kernel

theorem pass_llrlllllrrrllllrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1d8ce98ecc71d8c36738738e9c0d731b39874ec1d58eac26e9d11cb939723669cce60d9ae635cc3a741c6ce5c9cb91cce6399cc0e1b335cc6b9874e838d9cb93972399cc733981c1ab365e63cc26c3566ccf31e6136036b4d68d69ad01b398d9cc3b1d83ab1d584dd3a2397272e473398e67306ccd731ae61d3a0d8d9cb93972399cc733981c366b98d730e9d06c6ce5c9cb47339399c8383566ccf31d84d86acd5a9d2763b09b01b5a6b46b4d6807b1d8568f36366c2b40
  decide +kernel

theorem pass_llrlllllrrrllllrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.r pass_llrlllllrrrllllrlrrlrrl pass_llrlllllrrrllllrlrrlrrr

theorem pass_llrlllllrrrllllrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r pass_llrlllllrrrllllrlrrlrl pass_llrlllllrrrllllrlrrlrr

theorem pass_llrlllllrrrllllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l pass_llrlllllrrrllllrlrrll pass_llrlllllrrrllllrlrrlr

theorem pass_llrlllllrrrllllrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ab5a3969cb90dab35a6b41c6da31b5ab0e3661b56a399c9cb46db0cd98dc66c0f0ec6acd961c36ac6ace65c878736380db56a0
  decide +kernel

theorem pass_llrlllllrrrllllrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x72d3968f19cc6e339836c72e4d68e6731cce6071cd69ad1cb939720e1cd69ad1cce639720e36b4d4e5a72d0706b4d68e5c9cb90d66cc6b3661acda70d66d380db5a740d9ad35a1b8ce63c6730dab535a6b41c6d6b4d68386d59ad35a0e36d58701b6c0d69a9cb4e5a1acd98d9b30d66d386b36701b74e81b35a6b43c6731ccd1b66ac38db1c36c71b3037600dab53969cb40
  decide +kernel

theorem pass_llrlllllrrrllllrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.l pass_llrlllllrrrllllrlrrrll pass_llrlllllrrrllllrlrrrlr

theorem pass_llrlllllrrrllllrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6ad4e5a72d0dad35a3969cb41c6d9ad35a0e1b5a6a72d35a0e36b5a6a1c1b56a399cc73391b5ad35a0e36d8636d5a871bb0c0f0d9cb939723c6731e33981c36b4d47339399c8db56a1c6e8c6dab0cdc6078763969ca78ce6399a0e036b5a6b40
  decide +kernel

theorem pass_llrlllllrrrllllrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6d69ad1cb4e5a0
  decide +kernel

theorem pass_llrlllllrrrllllrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cb4e5a3c6731e339836c7339399c8d9cc733981e1ce5a72d1cce4e6720e1b6399c9cce473398e67303c39cb4d68e67273390706b4d68e5c9cb90d66e386b371c1acde89c359ba744e036d69ad0356a6b4d686db0cf18db619e30e6b4d68d726b9071b56a6b4d6838735a6b46b935c838dab535a6b41c06dab5035a6b472e4e5c86b371c359b8c359ba744e1acdd29c06dad35a06acd69ad0db619e31ba33c61b5a6b46b4d6838db35a6b41c36b4d68d69ad071b66b4d68380db56a00
  decide +kernel

theorem pass_llrlllllrrrllllrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r pass_llrlllllrrrllllrlrrrrrl pass_llrlllllrrrllllrlrrrrrr

theorem pass_llrlllllrrrllllrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.r pass_llrlllllrrrllllrlrrrrl pass_llrlllllrrrllllrlrrrrr

theorem pass_llrlllllrrrllllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r pass_llrlllllrrrllllrlrrrl pass_llrlllllrrrllllrlrrrr

theorem pass_llrlllllrrrllllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r pass_llrlllllrrrllllrlrrl pass_llrlllllrrrllllrlrrr

theorem pass_llrlllllrrrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r pass_llrlllllrrrllllrlrl pass_llrlllllrrrllllrlrr

theorem pass_llrlllllrrrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l pass_llrlllllrrrllllrll pass_llrlllllrrrllllrlr
