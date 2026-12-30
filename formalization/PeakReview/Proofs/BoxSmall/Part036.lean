module

public import PeakReview.Proofs.BoxSmall.Part035

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7860 leaves, numbered 278001 through 285860 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d69acd98d9b0d66ce1b360f1788db1ba41ad3671c9ce39c1a6d8d81ad359ad8735a1d35b0e741a6b4d68d69ad0e9435a738f0f46335a746b4e8681d68f426b6635b30d66cc6b3660eb1d610
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ad35a6ccd98d99b30d6736386b399c0eb1d61d68eb40db1ba7406b4d99b31acd986b3670d66ce0758ec3ad1e06d8dd3a01ad35a6d69d0d361ad3699b07a74763b066c3b336075a3ad09ad35a3a743a74435a6b4d99b0d66cd83b361b35b03d1e135a6b474d6874e881d68eb426cd98d9b30d66cc6b3660eb1d610
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b398d9b30d9b386cd9c0eb475a1374e874e88ec6731e33987638e70f3871e381ad35a3b1d8336356a6cb99a1b38d9c35c738366c6ce1ae36701b56a6b4d680d69ad1d8ec1f09b46b4d4e5a6a359b1b386b3c39c0dab535a6b403b1d8763b06731cce399b0dc71ce360d69b361ad35b06b4d6c3a6b6036c6b935c8d9cc6ce601d8ec3b1d83398e66c6ce1ce36371c1d3b0e70e74781b635c9ad1b398d9b001b56a399cc733986ccd98d99b300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b398d9cc367386ce703ad1d684dad3a1d3a2399b1cce61ce3639c7381e8f60cd8e6c738ec70d9c763839c7386cd8ec701b5a6b46b4d680e9ad1d8ec19b1b536c8d9c6d8e1b38d9c1b3636c6c366c6ce036b4d68d69ad00f87c19cc6cdc8d9ce1b4e9b606ce6c369cda036d46b98d7236731b398078ec3c783398e5b272d9c1ad369b60d69b360da6cdb06b4d9b01b635c9ae46ce63673001b56a399cc733986ccd98d99b300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ae4d7236731b3983ac75875a3ad0374e8e9d035a6b47339399c873a7474e838dad35a3969cb41c39d3a3a741c6d59ab50e0d9ad35a1d8ec3ac7606c6d5a8e6731ccd86ccd98d99cc0dc1b35a6b43b1d8763b03636ad46cd8d9366c6ce06e01b5a6b46b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6b935c8d9cc6ce60eb1d61d68eb40e74e8e9d035a72d1ccd8e66c1ce9d1d3a0e36b4d68e5a72d070e74e8e9d071b5a6b472d396838366c763b0ec7606c6ce6731cce61ccf18d99e3036d81b3a6b43b1d8763ac0d8db1cce6399cc36678c6ccdc606ec01b5a6b46b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x75a3ad0eb475a0cec761d63ac18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ad35a3969cb4399cc73391acd98d66cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x758eb0eb1d60ce63666cc6ccd986ccd98d99b306b3670d9ac3ad875a06d8d9d3a03ac761d63b066c6ccd8d66c3666cc6b360e6c787a3c0db1ba74035a6b363666c366c6cd8366c6b63361ad8d99b03ad1e87a3d035a6b46b4d6874e8eb1d806b4d6c6cd86b4e1ad35b0d69d81e2c6b4d68d69ad0e9d1d8ec00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1cd69ad1ae635c838dad35a3969cb41c39ad35a35c9ae41c6d69ad1cb4e5a0e0d5a9ad35a1b398d9cc3b31d981b86b5a6a399cc733986da38dd18db1c6cc0db606cd69ad0d9cc6ce61d98ecc0dc36ad473398e66c3671b31b38d81bb00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7670ece0ee9d0cd8774e866c0ce9d1d3a18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad35a3969cb43666cc6cce61acd98d66cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad374e866c6cd69ad0d69ad1ad35a0d86e9d0cd8d9ad35a1ad35a35a6b41b074e8ad35a6b473398e6721d98ecc3b31d606e0e9d166c6b4d68e67273390d6b1ad61d63b03701e9d1d8ec19b0eccd83ad1d681ad35a35c9ad0e9d1d63ac035a6e9d0cd8dab51b3a61b0dd266c6d58d8d83a747a19b1ad35a3669b343b1e1d8f0361b3363566cb646c6c0ecd875b075a3ad035a6b46b4d6874e8eb1d600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1d63ac3ac7583398d99b31b33661b38e6d870d99b6c381ace670d673383d3a3a743361e9666c06d8e9d1d3a03ac758758eb06731b33663666cc3666db0e1b336d1c0d673386b3670766c3b36036c6ce9d00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x735a6b46b98d73038e6b4d68e5c9cb9070e6b4d68d731ae6071cd69ad1cb939720e0d5a9ad35a1b366366cc3b31d981b61b356b4399cc733986dd3a0e36d870dba741c6db0c0db606ad4d69ad0d9b31b3661d98ecc0dc366b4d6873398e6730db61c6db0c6db0e36d8606db00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e670ece0ee9d0cd8774e866c0ce9d1d3a18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6d8e67273391cce6399cc0dc39cb4e5a399cc733981c36c7339399c8e6731cce606e1ce5a72d1cce6399cc0e0da9b51acdb1c359b8e0d66d8e1acdb1c06d9ad35a06cec71cc770cf18770e39c3b36a1c76380db56a06ad4d5cb43666e386ccdc706b374e8e9d070d66e9d1d3a0e036cd69ad039b1b6c33c636d8678c36ad4d5ad071dc386d69ad1ad35a0e3b36a1c06dab500
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6b374e874e89b0d66e9d0e9d1360f4e8e9d0cd87a7474e866c0cd69ad1e63cc18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6d58e5a72d1b3398d99cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b366366cc359b386b36703ac7584db1d28e6731cce61b6ad438db618db56a1c6d8c1ba7433636c6b61c3666c6cd8e0e9d1d3a19b1ab3563668dc1b336369b1b01b635a6b46b4d680d9cc6ce61acd9c359b381d63ac3b1d681b6374e81cce6399cc36d871b31b638e60d9b1b386cd8d9c1b36399b0d6c6b6036c6ad4d69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ad35a399cc733983b31d98758eb0370d69ad1cb939721b33663666cc3666e31b336606db035a6b47339399c87663ac3ac7581b86b4d68e5a72d0d99b31b3361b33663666c0dc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6e33c63719cc36ad4d69ad071b66b4d68386d5a9ad35a0e36b5a6a1c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6ccdc70d99b8e0d66e9d1d3a0e1acdd3a3a741c0eb475a1d68eb40d9ad35a1d3a3b1d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b56a3969cb46ccd98d99cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b366366cc359b386b36703ac7584dd3a1d3a23c6731cce61b66b4d6838db61c36cd69ad071b6c306e9d0e9d13636c6b4d68d69ad06c374e869b1b63566ad4360e9d1d3a19b1ad35a397272e436731b346b366366b037074e8e9d0cd8d69a9cb4d686b4d4d9b1e06e01b635a6b46b4d680
  decide +kernel
