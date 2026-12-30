module

public import PeakReview.Proofs.BoxSmall.Part009

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7367 leaves, numbered 76953 through 84319 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6ccd39d91e873cb23d0738d9c1aecd871d25d2c8eac3ab474235cb936364356d6a38ecc4e58e964759a0d72e4d8c751d6623d58ba4b51d4756268
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrl pass_llrlllllrrrlrllrllllrllrrrrlrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r pass_llrlllllrrrlrllrllllrllrrrrlrl pass_llrlllllrrrlrllrllllrllrrrrlrr

theorem pass_llrlllllrrrlrllrllllrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l pass_llrlllllrrrlrllrllllrllrrrrll pass_llrlllllrrrlrllrllllrllrrrrlr

theorem pass_llrlllllrrrlrllrllllrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x76668ba934d4
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r pass_llrlllllrrrlrllrllllrllrrrrl pass_llrlllllrrrlrllrllllrllrrrrr

theorem pass_llrlllllrrrlrllrllllrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r pass_llrlllllrrrlrllrllllrllrrrl pass_llrlllllrrrlrllrllllrllrrrr

theorem pass_llrlllllrrrlrllrllllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r pass_llrlllllrrrlrllrllllrllrrl pass_llrlllllrrrlrllrllllrllrrr

theorem pass_llrlllllrrrlrllrllllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r pass_llrlllllrrrlrllrllllrllrl pass_llrlllllrrrlrllrllllrllrr

theorem pass_llrlllllrrrlrllrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l pass_llrlllllrrrlrllrllllrlll pass_llrlllllrrrlrllrllllrllr

theorem pass_llrlllllrrrlrllrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x752ca
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l pass_llrlllllrrrlrllrllllrll pass_llrlllllrrrlrllrllllrlr

theorem pass_llrlllllrrrlrllrllllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7d455e8abad1d68535d2ca751d495ad8d699b6360d6c6b983ab547a0f45366731cce61d98ecc1d68eb4235b61d8762768ba474b31cce6399b0da6731b3360d99b1b361b3635b06b4d6c3a700e9d874e199cce636730eb1d83ad1e11b34d399b1b26ce391ad8e3939603ab66c73851eca0eba747a147a843d68f429aad56cd8d9c3c4d1ad9b1b306b54ecc1ea27a2828
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1e9ad5874e859ad366b1b36169b0d69b2cd82c3e8ab5a6b361ad35b0582
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1f195ad3a29aad59a4754ec8666b358d66b0eb1d830f4e8cad66b1acd61e260
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x763b0ec783398d99b1b386b370d9c1ce8f09b56a35a6b443c5e26731b2ce71c8d36c74a0eb370e70ad69ad191e595ad3283ad1e84d99b31b33661d63ac1d68eb423672c6b27356a46cce686d34e6a3b072cd2d59ab1356c8d5ac9d06ad9c7258ead0ecb1d09cce6399cc359ac6b358356a5a6c6ad4d86cb3635a6c10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x73398e66c36c71cc6ce398369ac6d686cdc1b36c3b04db1cb939688d59b2e478e392735a6a4399b1b2738e3646b638f12763969cb446b63539ab20dad1c6ce1b638dc1b36370d71c16b4d68d69ad09b38e4e58b66ac46ce38f1c39c722d69ad1ad3513665b34835ac769874e859b38e6c70d9c6ce0bad1e8474b2d3671b86ce385ad8ec3b1c21d2cb35c6ce1acdc178a3572e4b9641399cc733986b358d66b06b4d68ba744d8d96b4d689b0d69a974e89b1b2d5a93608
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1d8ec3ac7583398d99e31b33c61b38db3561c3671b58e06b4d99b0d69b3609b56a35cc6b9843b1d8758eb06731b3398d99cc3671b386ce367035a6b61cd6c136ad46b935c883b38d9ad331c3671b4d383ac760b5a6b474e847671b386b367078f05ad35a3a7420eb475a13666cc6ccd98758eb075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrlllrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrlllrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrlllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrlllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrlllrl pass_llrlllllrrrlrllrllllrrlrrrllrrlllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrllll pass_llrlllllrrrlrllrllllrrlrrrllrrlllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x74e8cad5d68eb43ad1e831cb39633666cd86ce6cd81ab6635b606b66366ce59a0d6cc76681d3a3d086bd1e87a263666b63b0e935a761d2341d56d636cd43a9d698323e9d1941e8a3599abb871d276c38e91d2c8eb4c3ad34743d8b349d47548ea5d24356b53d2cd8c3a7660f5131e9669a83d513d14
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x75a3d0aeb475a14
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrll pass_llrlllllrrrlrllrllllrrlrrrllrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d69e8cb35a72cd3366c61ad356cc17a286b4d74ec3a742c166b4d66cc6b3661758eb09b435a6b366359b30bb1e1360b0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4d66cc6b3661758eb09ad0d69acd98d66cc2eb1d613682c
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4e9ae9669874ea166b4d9c6ce1acd706b4d9b0d69ad81e3c3c46acd69ad0e9d1d3a035a6b38e70e71ce0cd9ad35a1b02eb47a10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ad35a74b34cf4599d63b0eb1d831ad33666c6c9b38d8d670738cf181aec5e2635cb39723581aeb47853566b63b0d69c2f1435e2a6b972581e8f43d106b4d5ad98eb4c3a743a7561d3a0c17a29ad399b1b63a66b4e8361ccd8db1ad1c1d3a2b4d69ad174e89b0e9569ad352d3607568eb43ad1d681ad35a35a6b43a7474e80d69ccd8da69c366c73383569b2cd86b4d66c0eb475a1d68f40d5a9ad35a1d3a3a7402eb475a10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllll pass_llrlllllrrrlrllrllllrrlrrrllrrrlllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1d5a9ab6472ba745356cc8763b066b358d66b0ec75830f8e70ad69ad14d996ad4d88e6c73856b4d68a72e4d8b56a6ac43d1e83359ac6b358758eb060
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x73398e6730d66b1acd60d69ad174e89b1ab52e5a72d1361ad35a2e9d136365cb4d689b04
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x78b33b1d8763b0636699b34d9399b1b239c678c0d762f131ad9cb1ac0bd1e84d9c735a6b46b4e8386ce39ad1c17666c3ad8235ad8d68761d9897662c9cd9ab0e371c36c71b382d9cb19b1ccdc1b4cd8d6c10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x78b93b1635a3969ad1ccd8e66c1b3635c35b1c35a6d1ad86b6380d99b3658e59cb035a66acd97239c72762e41d9ac0b666b63b0e935a74748d1d69b07966c63a139ab535a6b41c6d9ab50e1cd5a9ad350e36b4705cb935a3666cc6b360d9ac761d63c0e70d59b2d46cb39721ba0d69a9acd8d91e2f11b86b4d68dc08
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x766c3ad83ad1d6833cc798758eb0635a67361adb073398ec1ab365a35b435ac76074eac3a743a7461cce6399cc3666cc6ccd9835a6b4cd86b4d9b06b4d66c35a6cd803ad87a1e8f419e63b0eb1d60c7638ec4ec74748d6399cc73361b33663667306b4d6c3a7435a6b61ce802ebd1e1e89875a84e66c7635a6b46b4d68387338e6b4d68d69ad0705e9d1d63b066c3d2e933608
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7638e70ecd871d8e0dc7874e39c0b5a6b46b4d684e71ce3872e616cd5ad08db536c871d8e1b566cb0e3b1c1d38ec70ea71d3816b4d68d69ad09ce3639c70dc71e382d9ad35a10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x73398e6730eb61c7631b6ac38f1835a6a72d351acd8d9c359b87381b66b4d681ad8e59cb0db5606cd58e5c9ce30db35a60d9ad1b68136c72e4e5c88e669ad1ccd8e66c1b6370d70d6c709cd69ad10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e3398e6730ec71ce1dc38e7035a6b472e4e5c86ce36d1c3666d383671b4e1b38d9c06d9ad35a06d4d5a8db19cc6ccd86d38d9c3671b80db56a06b4d68e5a72d0d99b386ccd9c1b38d9c359b380db35a6b40d59ab51cce364d9c71ce06dab50136c72e4e5c88d96c9b2e6706cd9726ce390db60db46e0d9ad86db06ce09cd69ad10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrllr
