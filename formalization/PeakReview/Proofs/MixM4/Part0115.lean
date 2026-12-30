module

public import PeakReview.Proofs.MixM4.Part0114

/-! Mixed root 4, leaves 2258465 through 2277887 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrlllllrrrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd99b30b66ccd984ec5c8dac9759c272e43669b31b3616ccd98d9b1b3609acd662d9acd611b3364d9b1b360b66d842d6b3616d689cb47662e939686ccd6366c6cd82d66b1b34d9a136cd16d88d99b1b36366c16b363669b3426d9b0b6c4135a6c6b4d872e4d6371685b36359b0e5a6c72d3608d5d29ab51ab1b2d92e926ad4d5a8d59b0d6cd86b66c1763b09d3b22b6416ad4d8d8d64d9b1b361ad36365608
  decide +kernel

theorem part_lrrrlrrrlllllrrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrlllllrrrrrrl part_lrrrlrrrlllllrrrrrrr

theorem part_lrrrlrrrlllllrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrlrrrlllllrrrrrl part_lrrrlrrrlllllrrrrrr

theorem part_lrrrlrrrlllllrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlrrrlllllrrrrl part_lrrrlrrrlllllrrrrr

theorem part_lrrrlrrrlllllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrrlllllrrrl part_lrrrlrrrlllllrrrr

theorem part_lrrrlrrrlllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrlllllrrl part_lrrrlrrrlllllrrr

theorem part_lrrrlrrrlllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrlllllrl part_lrrrlrrrlllllrr

theorem part_lrrrlrrrlllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrlrrrllllll part_lrrrlrrrlllllr

theorem part_lrrrlrrrllllrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllllrlrlllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1c
  decide +kernel

theorem part_lrrrlrrrllllrlrllllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b66c6cc2d5b36366c13ad3617666a23b3345d9a6c2764bac4366c6cd86cd8d9b066cd8d9b0d9b1b360c6b4d68d9b1b360cd99b31b36366c186cd8d98d9b1b0cd9b1b31b36366c18da66cd8d866cccd9b1b360835b3636616b66c6cc275a6c2eb3447598bacc4e97486cd8d9b0d9b1b360cd9b1b361b36366c18d69b46cd8d9b066ccd9366c6cd82366c6cc6cd8d9b05b34d6366c6cd826ccd9b1b360b666cd8d9b040
  decide +kernel

theorem part_lrrrlrrrllllrlrllllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x738d9b1b360b9c6cd8d6c1366c6cd8d9b05b34d9b1b3608e66cd8d9b05ce366c6b609ad9b1b360b56cd8d9a10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd83366c6cd86cd8d9b061b36366c366c3366c6cd86cd8d9b04d9b1b361b363619b36366c366c6cd83039c6d3685ce369b09b34d9b1b360b99b3635b0473369b42e66d36135b363985ad9a6c21ad8d6c366c6cd835b1b46d9b0366c6cd86cd8d9b06cd8d6c366c6cd80db0d6c6b61b36366c16b6368d9b1b3609b36366c366c6cd83366c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrllllrlrllllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrllllrlrllllllrl part_lrrrlrrrllllrlrllllllrr

theorem part_lrrrlrrrllllrlrllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l (by decide +kernel) part_lrrrlrrrllllrlrlllllll part_lrrrlrrrllllrlrllllllr

theorem part_lrrrlrrrllllrlrlllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1c
  decide +kernel

theorem part_lrrrlrrrllllrlrlllllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d9ac2d6cd84ec5e235b336619acd9a6cd82766c33ad10e69acd985b6366cc26d6c2e6d846ccd98d9b1b360cd99b31b36366c18d9b36366c19ad3666cd0836e16dc272e46b59b30b66b36613ac5da21b366c2e73613716e2366b1b34d9b066cd63666cd826cd9b382d9b35840
  decide +kernel

theorem part_lrrrlrrrllllrlrlllllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ce366c6b60b9c6b635a135a738d9b05cd359b308e66b635b05ce35b1b426cd8d9b1b360b669b36366c10d9a6cd86cd8d9b06cd366c36cd81ad8e71b360e6c6b36606d86cd8d9b0d9b1b360b66c6b61b36366c1366c6cd86cd8d9b066cd8d9b0d9b1b3608399b36173366c26cd9b0b66cd8473366c2d9b361366c6cd8d9c17335a6b421acd8db360d66c6c366cd86cd9b03a35a6d1b36366c1b4d8db3606cd8d9b1b360d9b1b34d9b01b40
  decide +kernel

theorem part_lrrrlrrrllllrlrlllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrllllrlrlllllrrl part_lrrrlrrrllllrlrlllllrrr

theorem part_lrrrlrrrllllrlrlllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrllllrlrlllllrl part_lrrrlrrrllllrlrlllllrr

theorem part_lrrrlrrrllllrlrlllll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l (by decide +kernel) part_lrrrlrrrllllrlrllllll part_lrrrlrrrllllrlrlllllr

theorem part_lrrrlrrrllllrlrllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b62db13b345e623b176274ba4399b3616cd9b09b36366c6ce0b9c6b4d68473366c2d9b384d99b3636705ccd6c6b420b972762ec472e4e5a1b39c2d9ce135a738e705b366c2367385ae709ace71ce0b5b36104ecc5d989d2e91d2e4d686b358d9a6cd82d9b1b34d9b04d6cd685b366b08d66cd8d9a16ccd9b1b309d9a6c2db336105d2e935a35a6b0d99acd9a173366cc26d6c2db446b669ac2d6cd3584ecc5d98823a574a6b51ab5356873369b42e66d36135b3639c16b669b08dacd856d9c29d98bb31416ad4d6a3569b0d7385ae709b9c68b6ce11d98af314e974a09ab536366c35b34d85ad99b09d98bb311d98ae94d6a0b56a6c6cd87598bb313a5d23a5729ad410
  decide +kernel

theorem part_lrrrlrrrllllrlrllll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l (by decide +kernel) part_lrrrlrrrllllrlrlllll part_lrrrlrrrllllrlrllllr

theorem part_lrrrlrrrllllrlrlllrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b0b66c69b3618e71ce1b36366c16cd8d8d9b1b360c366c6c6cd85b2d9b1b0c366c6c6cd866cd8d9b0d9b0c6cab6560b66c66cd8676631ad8d8d9b1b360bad8d6861b2d9b1b0ba91b36366c366c3366c6c9b363618d956ab04
  decide +kernel

theorem part_lrrrlrrrllllrlrlllrlrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d8
  decide +kernel

theorem part_lrrrlrrrllllrlrlllrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1acd9b0cd969b36366c18dac66d99b308d69a6cd866d630d9b1b1b3619ad9c31b2b35835a6cd366c19ad3666cd826d9b42db35846ccd366c6cd833666cc6cd8d9b0636cd8d6866b666cc306b366366c6cd83359b346cd8d9b04d6c6cd8d9b05cd8d66cd08d9b1b1b3619b36366c366c6cd831ad364d9b0cd99b31b36366c180
  decide +kernel

theorem part_lrrrlrrrllllrlrlllrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b0b66c6cd86cd8d9b04d6c6c6cd866ccd98d9b1b360c366c6c6cd85b4cd9b0c366c6c6cd866cd8d8d9b0c6cab6560d6c6d1b36366c16d368d9b1b3609ad8d68d9b1b360cd99b31b36366c11ad36366c6cd82da6d1b36366c1366c6d1b36366c19b36366366c6cd821b36366c366c6cd8366c6cd86d9b0366c6cd86cd8d9b06b3668d9b1b36035b0d9b1b1b3619b36366c366c6cd826cd8d8d9b0cd9b1b361b36366c180
  decide +kernel

theorem part_lrrrlrrrllllrlrlllrlrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlrrrllllrlrlllrlrrl part_lrrrlrrrllllrlrlllrlrrr

theorem part_lrrrlrrrllllrlrlllrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrllllrlrlllrlrl part_lrrrlrrrllllrlrlllrlrr

theorem part_lrrrlrrrllllrlrlllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l (by decide +kernel) part_lrrrlrrrllllrlrlllrll part_lrrrlrrrllllrlrlllrlr

theorem part_lrrrlrrrllllrlrlllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6e4adb3853a5d98a3568e71c6cd85b3366c26ad0bb315e629d2e946ad4d5a86d36366c6cd82d9b1b36366c13669b36366c16ccd9b1b3608d96cc572d9b1ac29ad92db34d8504e95d29ad46ac6ce3366c2db24d5a174ae535a8d5a9b0d99b3636685b3366c6cd09ad9b1b0b5b33611b64aeb3614e974a08
  decide +kernel

theorem part_lrrrlrrrllllrlrlllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b66c6cc2d6cd8d9a13ad345d99a23b3345d66274ba4366c6cd86cd8d9b066cd8d9b0d9b1b360c6b4d8d9b1b360cd99b26cd8d9b046cd8d366c2d9b1b31b36366c1365b3616acd9b1b36082d6cd3585ad9a6c27662ecc47662ecc4e9721b363668d9b1b360b66c6cd1b36366c135a6c6cd8d9b05acd366c6cd823666c6cd8d9b05b336366c6cd826cb66c6cd82d66cd8d9a104
  decide +kernel

theorem part_lrrrlrrrllllrlrlllrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cda6c2d9b36135b36366c16b5b1ad08d6d3616b66c275b1b0bb33610d6c6d1b36366c16d368d9b1b3609b36366c366c6cd82d9b1b361b36366c11ad8e3670b69b46cd8d9b04d9b1a6cd866cd8d98d9b1b36082d9ce16b9c26b9c6e0b5b3611ae70b5ce13b345d9886ce366c6cd82e71b3635b04e71ce1b36366c16b4d8d9b1b3608d9c6cd8d9b05ce366c6b609ce36366c6cd82d69b1b36366c104
  decide +kernel

theorem part_lrrrlrrrllllrlrlllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrrllllrlrlllrrrl part_lrrrlrrrllllrlrlllrrrr

theorem part_lrrrlrrrllllrlrlllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrlrrrllllrlrlllrrl part_lrrrlrrrllllrlrlllrrr

theorem part_lrrrlrrrllllrlrlllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrlrrrllllrlrlllrl part_lrrrlrrrllllrlrlllrr

theorem part_lrrrlrrrllllrlrlll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.l (by decide +kernel) part_lrrrlrrrllllrlrllll part_lrrrlrrrllllrlrlllr

theorem part_lrrrlrrrllllrlrllrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b398b5a72e436c6d86d636c19b636c36c6d830d9b16cd89b636c36c6d833a746d3a1836c5b626d62dcc474ba4eb16d886cd9c366ce0d6738e706cd9b038d9ce16ce709b34e71ce0b9c6d361072e4db16d88e5c9d8bb10d9ce1b361b366c367381c6e70dce0d6cd86b9c0e0335a72e46b4e5c86d8db0db1b60cd9d1b4db061b362d69ad0da6d86d8db06738e9d0c1b62db136b45b988da5d275a2dcc4366ce16cd9c26cd8e71ce0b9c6b636846b98b67384d99b4e1738da6d0839726d8b6c472e4ec5b621b39c2d9ce1359ce39c16cd9b08d7385ae709ace71ce0b66ce1018
  decide +kernel

theorem part_lrrrlrrrllllrlrllrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b358d9b0d9b16b4d68366c6cd86cd8b66c435a6b46b4d6872e4db17623972762e906b4d68d69ad0e5c9cb91ad397203366b51b35686b4d68d5a9ad41b368d9ac366c5ab535a81ad4d6a356a6ad439726d8b6c472b94ec5d8a0d6a6b51ab535872e4e5c8e56a72e5018
  decide +kernel

theorem part_lrrrlrrrllllrlrllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l (by decide +kernel) part_lrrrlrrrllllrlrllrll part_lrrrlrrrllllrlrllrlr

theorem part_lrrrlrrrllllrlrllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae9365b6235b235a6b9866c8e71ce19cb93a5d21ad8d6c366cd86cdc0cda6d86d37381c0d696ce709ae62d9b4d846b4b724738e3670b9c71b386356a86e70b7384d738d85b39c237316e626b99b0b6738439c6cd8d6c1ce36b41b8d8d9b1b360e71b3635b01d1ccd9c2e71ad8da139c71b385b38d9b1b36080cd6c9cb91ae46b4d722d91ad2dc936cd16b66c235a5b923666ce1738e3670c6ad504
  decide +kernel

theorem part_lrrrlrrrllllrlrllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d68d69ad0e5c9d2e91ae4d720d69ad1acd687339c2d69cb90397274b91cb93a5c86e70b73136738d85b39c2365b989ae4b673841ad397235a72e436c5b626d9a2dce11b62db136cd16e7080cd5a9ad46ad1ad35685ab535a8d5a9ab50d69cb91ab535ca09b2b94e5b98a3568d696ae626ad0b95ca762ec51cae5395a86e70b7384d9ce3985b39c23695b98a6b98b5ce1410
  decide +kernel

theorem part_lrrrlrrrllllrlrllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_lrrrlrrrllllrlrllrrl part_lrrrlrrrllllrlrllrrr

theorem part_lrrrlrrrllllrlrllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_lrrrlrrrllllrlrllrl part_lrrrlrrrllllrlrllrr

theorem part_lrrrlrrrllllrlrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.l (by decide +kernel) part_lrrrlrrrllllrlrlll part_lrrrlrrrllllrlrllr

theorem part_lrrrlrrrllllrlrlrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad3635a6b435a6c72e4d68366c6b4d86ccb5a6b40d9b1b361b36359b06cd8d9b0d9b1b36038dc5e272e46d8ba4ec5d887370b9b84dc5b2366ce16ce709cd6c2e736105cb935a397278b90dc5b89cb91b9c2dce136c5b6209cb935a3b1789cb90d9726b4736c2e6d84f16e20b5a6b1cb935a1cb4d68dc5b89cb90435a6c6b4d686ccb9c6c46b2d69b0d996cd21b36366c366c6cd8366c6cd86cd8d9b01c6e2dc4e5c8d9b3616cd9b09b8b710db86d873866d8d9ac36c6cd60dc6e0d8365b26b47370b9b84d96c86e370d8b66cd86cd86cd87035a6c72e4d686b4d68dc5b89cb906b4d8e5a6b435a6c72e4d680e0
  decide +kernel

theorem part_lrrrlrrrllllrlrlrlrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d68dc5b89cb90e71b16d8db0e70c35a6b1cb935a1ce362dc6e1b10d9b1ad3686b4d8e5a6b41b3635a6c366c6b4d6038dc6cd616e366b09b68b6e11acd6366c6cd82d66b1b34d9b04d9ce366c19b4d66cc21b36359b34366c6b366836d1b70363669b1b3619b3366c366c6cd826ce3670cd9ac6ccd9b041ce6c2e73613716e2366c6ccd9a16cd8d66cd09b366c2d9b3610dc6d61b8d86e37071b3663669b360d9b31b34d9b0366b61cd9b03681e2dc4e5c8db3585b66c272ec436e16d89cb91b362da6cd984d96db0839726b46d8b6e139721b8b64e5a39b361739b09b8b7101d0
  decide +kernel

theorem part_lrrrlrrrllllrlrlrlrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1cb935a3716e272e4365c9ad1cdc2e6e13716c82d69ad1b2d935a1cb935a3716e272e4135a6c72e4d686b4d68d96c9ad05b3635a6b435a6c72e4d682366ce16ce709b5b0b6d846b670b67384db8d85ad66c21b363666cd82d9b1b336684da6ce705b8d9ac2369b1b36366c16cd8d9b1b3609b368d9b1b360b59ac6cd366c105ae70b7384db16e237385b9c26d9b0b5ce10dc6cd616e366b09cda2e6d84738d9b1ad82e71ad8d684d9b1b38d9b05b36359b34209b6c2db6139788db336616b59b309d8bad10d9b3585b366c26da2db11acd98d9a6cd82d9b31b34d9b04d9ce366c16cd9b3082dc5b89cb91b66b0b5b3584ec5d88736c2db84dc5b2366c6b36685cd8d66cc26b5b0b9cd8410
  decide +kernel

theorem part_lrrrlrrrllllrlrlrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlrrrllllrlrlrlrl part_lrrrlrrrllllrlrlrlrr

theorem part_lrrrlrrrllllrlrlrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrlrrrllllrlrlrll part_lrrrlrrrllllrlrlrlr

theorem part_lrrrlrrrllllrlrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c35a6b46b4d68366c6cd86cd8b66b40d9b1b361ad3635a6c1b36366c366c6b4d80d9b1b361b35a366b06cd8d9b0d9b1b3606cd9b1b360d9acd8d9b035a6d1ad368366c6cd9b1b3606b4d68d69b403666b1b8db0d8e9d1ce07368e706cd366c366e1b636c39c0dc6c1ad3639726b43669738d8c3665ad35a1b34b9c6c606cd8cd69ad0db1b61b636c19b4e8da7430d9b16cd89b636c369b60ce7473860e5c9cb91cb9397886d8b6c4e5c8d7385ae709b62db1072e4d68e5c9cb90dc6d86c66e62dcc4dc5b88039b46e0
  decide +kernel

theorem part_lrrrlrrrllllrlrlrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d8d6c39d0
  decide +kernel

theorem part_lrrrlrrrllllrlrlrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d2e939723972762ec439b1b361ce1c6b70d6c36c6d83839c6c6738e70c6d8e6c39c336c6d86e3707035a6b472d935a1cb935a3716e272e41ad3639726b439c6c5b2dc4d680e5c9cb91ad39721b98db0db346e7038d96d89ad2d73841ad397235a72e436c6d86d6373066d8db0db1b60e0762db139723b176272ec4366cd85b366c26d8b6c46b98b99b3613699ad9b083c5b6272e474ba4e5d887370b9b84dc5b88d9b385b36709b5b0b736100
  decide +kernel

theorem part_lrrrlrrrllllrlrlrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d69ad1ad35a0d9b1b361ad35a35a6b40d9b36366c1b36366c39c7386c6e3606b4d8d726c1b36366cd8d9b035a6c6b4d80d9b1b366c6cd81ad35a35a6b41b36366c35a6b46cd681b8d8d9b0d9b1b9c1ce360e66c73361b34e71ce0e71b4d80d69b46d366c6cd80d9b1b361b3636371b06cd8d9b0d69b9c1ccd81ad368d69b00
  decide +kernel

theorem part_lrrrlrrrllllrlrlrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrllllrlrlrrrrl part_lrrrlrrrllllrlrlrrrrr

theorem part_lrrrlrrrllllrlrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlrrrllllrlrlrrrl part_lrrrlrrrllllrlrlrrrr

theorem part_lrrrlrrrllllrlrlrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlrrrllllrlrlrrl part_lrrrlrrrllllrlrlrrr

theorem part_lrrrlrrrllllrlrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrlrrrllllrlrlrl part_lrrrlrrrllllrlrlrr

theorem part_lrrrlrrrllllrlrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlrrrllllrlrll part_lrrrlrrrllllrlrlr

theorem part_lrrrlrrrllllrlrrlll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd36366c6cd82d99b1b36366c14d99b3636685b3366c6cd08d99b36358572d9a6b0a6b59b0adb3850d9b1b361cb935a356a6b505b36366c3969ad1ab53609b363674c35a6b1ab360b66c6cd86b4d8d9b046cd8d9b0d5a6c6cd82d9b1b361b36366c1366c6cd1b36366c16cd8d6366c6cd820
  decide +kernel

theorem part_lrrrlrrrllllrlrrllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b363668d9b1b360b66c6b1b36366c14d9a6c6cd8d9cc16b36366c6cd82359c6cd8d9b056ccd9b1b3429b3366c6b0ad6cd361435a9ad46b361ae70b5ce13b345d988f315e4a74b9416b536366c3731762758ba474ae535a826cd9b1b360d9ad8db03b31766274b91cad4d6a0b66c6cec61d2e935a356a6c11b36366c356a6ad46ad360b66c6cd86ad4d5a8d9b04d9d8e86cd86ad4d8d9b05b36366c3566c6cd820
  decide +kernel

theorem part_lrrrlrrrllllrlrrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrlrrrllllrlrrlll part_lrrrlrrrllllrlrrllr

theorem part_lrrrlrrrllllrlrrlrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c14d9b1b31b36366c16cd8d98d9b1b3608d9b1ac6cd8d9b056cd36366c6cd829acd8d9b1b360ad9c6cd8d9a14366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d69ad1ad4d6a0b66c6cd86b35a35a6b5046cd8d9b0d9ac6cd60b66c6cd86cd8d9b04d9b1b361ab5356a366c16cd8d9b0d5a9ac6cd820
  decide +kernel

theorem part_lrrrlrrrllllrlrrlrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b05366c6cd86b36366c16cd8d9b0d9b1b3608d9b1b346cd8d9b056cd8d98d9b1b360a6cd36366c6cd82b669b1b36366c14366c6cd86b35a35a6b505b36366c366b46b35a826b535a8d5a9ac3969cb91cad4e5ca0b69ad46b361ad3972356a72e5046cd8d9b0d5a6ad46ad356a0b66c6cd86b4d5a8d66ad41366c6cd872b94e56a356a6ad416cd8d9b0d5a9ab51ab535820
  decide +kernel

theorem part_lrrrlrrrllllrlrrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlrrrllllrlrrlrl part_lrrrlrrrllllrlrrlrr

theorem part_lrrrlrrrllllrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlrrrllllrlrrll part_lrrrlrrrllllrlrrlr

theorem part_lrrrlrrrllllrlrrrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9d8e86cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b363668d9b1b3609b36358d9b1b360b669ac6cd8d9b0435a6c6b4d686b4d8e5a6b416cd8d9b0d69b1ad35a09b36369b0d9b1ad360b66c6cd86cd8d66c11ad35a35a6c397278b91cb93b1720b66b46cd86b4e5c8d69cb904d69b1b361cb93968e9749ad05b36366c39726b46b4d6820
  decide +kernel

theorem part_lrrrlrrrllllrlrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b3635b035a6b46b4d682d9b1b361ad35a35a6b41366cd8d6c1ad8d6c3b1d81ad368d69b05b35b1b60d9d3a0d69b1ad3608d9b63b06ce9c1ad35a35a6c16cd8d9b0d69b1b3609d8ec3a70d9b0d66c6cd6c60b66c6cd1b36366c10e5a6b472d35c86cb64d68db16d89e2dc416b4d68d69ad0e5c9ad1b62e4e5c826b4d8e5c9b0d69ad1e2d939682d66c6b4d86b4d8e5c9ad0472e4e5c8e5c9ad0dce16e709ad9b0b5ce11b9c2dce13ccd85ae7082d69cb91ad35a1b62db136b45b6236c5b627668b73104e9749b46b4d9b1b3606b66b0b66cd613b45d88eccd85b59b09d92ec416b4d8d66c36d85b6c278bc47662ecc4e974820
  decide +kernel

theorem part_lrrrlrrrllllrlrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrrllllrlrrrll part_lrrrlrrrllllrlrrrlr

theorem part_lrrrlrrrllllrlrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361b36366c1b36366c365b3606cd8d9b0d9ad1b35a0d9b1b361b36366c05b36366c366c6cd82d9b1b361b36366c1366c6cd86b4d68d69ad05b36366c366b46cd6820
  decide +kernel
