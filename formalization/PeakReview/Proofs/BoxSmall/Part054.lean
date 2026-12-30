module

public import PeakReview.Proofs.BoxSmall.Part053

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7957 leaves, numbered 419054 through 427010 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6d8d6c363670d9b1b1b38366ac72ce586e1b363706d368dc366c0d6c6cd1cd9b06cdc1b34e6c3b072ce58d366ac6cd835b360d99ad361d80d5a9ad35a1cb4e5a3666cc6ccd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ad35a35a6b43a7474e836366b4d686b4d4d669b341b0d5a9ad35a1d2e91b1b3563566cb0d835c9ae47663b30763b09b1cb4e5a3666cc6ccd8359b1acd86b3670d67036d81ad35a3ac6cd60d36356a6cd8d91b2e4e71c86db00d69b36339b1e0d39a1ad35a67307c787899d3a3a7430eb366035a6b46b935c86b98d723b31d980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x73398e6730db56a1c6db0c6db0e371835a6b472d39686b39359a359b31acd81b86cd58d59b2c361ab535a6a3669b26ce390dc369ad1b073398e668d99b31b3398359b386cd61ad35b0e6b40e6cd69ad0356a6ce3646cb93b1c721cd6b4d40e669b26ccd8d9c1ce39c39c781cd9ad3a06cd8d9b0db5600db1ad35a397272e40e5a72d1e3398e66c1b36363670d9b1b0da6b46da1ad873370ec0735a6a6b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ccd399c8e66c78ce60d9ab51ab365b21b1b368e1b635b0d8d9c1ad35399a6c8d99c6c9b38e39c0db60d69ad86e0d9b2c72ce586db06cd8dc039ad35a3969cb40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6d8d69ad1cce4e6720
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cce6399cc3666d8c6ccdc60d673386b399c1b3a7474e866c35a6ccd80db1d335a6b40e5c9cb91e3398f19cc1cd6c38d9c39b1c6cc366ac6cd1b1cd8d86d3636366c07366b4d680e6731cce61b33718d99b8c1ace670d66ce0d69b361ad366c074d9ad35a072d3968e6731ccd83671b1b38e1b3635b0d9b1c0e6cd69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ad35a397272d0d99b31b33661acd98d66cc0dc356a6b4d6872e4e5a3719b31b336606e0d69ad1cb4e5a1b3366366730d99b31acd981b86acd69a8e5a6a6ccd8d9c0dc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cce6399cc36b56a1c7631b6ad438ed860
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6b4d68e5c9cb90db61c6e31b6c337186d8d69ad1ad35a0d8e6ad4d69ad070db1ad35a35a6b41b1cd9ad350e036b56a0d5a9ad35a1b8cd98d99b30e6b561c6d8c6da38d981b6c0d69ad1cb939686db0cdc636d866e30db1ad3535a6b41c7366c386d8d59ab50e39b1c06dab506ad4d69ad0d99b1b3361b8e3663671b036d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x74b3633a59a66cd8d9b0d69b3835a6cd86b4d6c0f4787886ccdc71c9b638e4762e4e9606b35a71ce1d3b0e7068f2ce58d681ab5a6b61d35b075b0f41a35d8e3b13b1d1d23a59a0d73a3c3d1e0c7669b01d3a8e743d1e80d75a6c3a3a4eb31748e966c0d99ae5c9b18ecc3acc7435acc758748d61d69b03599af47a1e898d7662e93a58d0d6b1d69835a9e966c61d3b303d161aecc59d4b1ad06ba74749d3a318eb4c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x72ce58d68f2cd86d5a9b34d9073b41b639b3960db81d68dccd8d939c71b8e039b66c0d9b39672e41db01b33671c78e1ad8f0f1c1d38e93a583b36360d72ce58d61d983666b63c3b13b1d1d235875a6c1e59b18e80d78e3c4f1723a59d2c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b363c5e3878bd8706b9672c6cd0ecc3ad344f2ce58d687476620
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e38e4e71c8d378f0c6e9d1d3a0766c36ad4d5a81b34e6c36c6d9b01b3763b08ecd1b671b26ce36700d66cd1b4e72ce5806b4d5ce33c630e9ad660e6bc78789874ea035a69cec3c3787839d6c1e1db0e0eb4d687476627669a3a3a90366c66cce68d6d8366731d8359b31ad9ad06b63b603a751d3a1e8f406bb172762e46cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6eb0f0ed1c371e1e23a59b0dab5366c61c75b0e1b66c38db1c1bc7878f036e9d03b3961b6c0d9af11b7486da36d01b3398d9b19b6360d6c6ccd9835a9ad33566ac6c1ad35ad300d9a6c738dc39c70ec786e1b8e0d738761d8e1ad9b0ec3b103a59d2c6b1cd8e3670d9c6e0d9a6d86cdc1b363b035b1d86b4ec1d3b30e9d806ae71c9e38e474b3a580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1d8ecd83760f386d5a9b2d9074ee03b1dc9cb906ec1e636cb99c3c71ce380e79b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6e4dc8ecc59d4b0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1e2ce58d68dad8787386d8f0dc1b9672c36cd583a760dac6d686e06cd363566ad46cb93671c835b368359ad8d9b0760d69a7338d939c71b3836c71c9d38e9075b1ad06b9672c72cd83b300d99b8e393c71c8ec59d2c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b358e71b8e1e2dc706ccda6b60ec3cd87435b363672c1e61d9b0e80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1cecd83e0db687839e59cb07b076b0e0eb31d1d274e8e90f19cc6e33986d59ab50e3b1c36b61c7381b34cd8d9b1b0d99b1b360d666c6b4d636c1b336399b403966c6b1ccd8d9399b1cce0d9b1c6b8e1b363c3b1c03b1749d8b1b3473398e66c36c71b386ce360d9b1ad86b6386b635b0d6c7601b33659b2e472e4e580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1d8ec370dc783a768786db0f035b4d1d8798e1d9b18e8ecc435a6b47339399c86ccd98d99b30e671ce387338d9c039672c6b46ad4e5a6a3669b26cce3640f1c727638e474b3a586b4d68e669cb43666c6ccd86ce3670d9c701ad3366ac6ce580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x763c39c3cd87878e0ec79c1bc1d9b0ecda83b1d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x72f13788eb4d874749d662e90
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1bd871bb383d07b0e379c1e0371d9b0e3b1c36d4d96c871d8e0ee4e5c86dab0763c1b65b38738e71c0db60f361e00ecd86e71c738dc1ce38f1e1b8036763cbc4e5e20dd839bc5c9e2e41ec0e7789b907b07378b3960f406cdc8dab5a399a72d071d9b0e1b5a6a72d35a0e36b61c1b99b1ccd8738d8f1c7380db60db64e5c86e0d9ccd8e66c3c71ce1ce3606db06d9672c37007c5c9cb90d9d8e39c39c7383b1c7387638dc00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6b761e1cf383e06ec3c39d9b07b00d9e3398e6730ee1c731d6d438ec603b93721b65ccd1cce399b00e6763b36c839d83b1b66cb06ec0ec6e5c9cb9c06ee074dcb939c720f6806e399cc733986dab50e3b8636d5a871e8c06f1789e2e439cb4e5a399cc733600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllr
