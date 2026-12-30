module

public import PeakReview.Proofs.MixM5.Part0008

/-! Mixed root 5, leaves 195055 through 217001 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllrrlllr : start.l.r.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ccd9ad87360e66cda6d0d7380d9b86d86cda369ad835b1b3681b39c36c36c6b61b36366c1b4da35b1ad802d6e3c1aec76078e366b61b360ec71ce369b4366cd804d9b46cd686b6366d06b4d69b3435a6cd606d36366c6cd83666b4d6835a6cd36686b4d66b01ad366c35b1b360d9ad1b0d6c6cd86c6cd8366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d6cd83669b346d016d36c366d0d69ad1b360d9b4d86b6686b4d68d9ad035b1b1b361b1ad366c36cd8369ad1b0db346c6cd808
  decide +kernel

theorem part_lrrrllrrlll : start.l.r.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l (by decide +kernel) part_lrrrllrrllll part_lrrrllrrlllr

theorem part_lrrrllrrllr : start.l.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b4d68d69ad0e66b9c3b05cb4eb174835a6b46b4d686b98b5a435a69acc6b35a6c35b34359acd61ada0bac5d89d68ba906b33663ac74763a174b4835a6b1acd86b4d68d69ad06b36366c365ad35a06ccd4e969d29ad343569ad2d980
  decide +kernel

theorem part_lrrrllrrll : start.l.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l (by decide +kernel) part_lrrrllrrlll part_lrrrllrrllr

theorem part_lrrrllrrlrllll : start.l.r.r.r.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b3635a35a6b46cd60b5a6c6cd8d9b04d9b1ad1b36366c16b4d8d9b1b3608d9a6cd8d9b05acd6c6b426cd366c6cd0b59b34d610d69ad1d2d396872d3717239b616e89b5a2ec41ad358d66b0d6c5cb4e5a06b36359b0e66973348d9b1b361acb5905ad3a5a359ac366cd35b05d66d09b366c2dad11d69b0bb3135acd685d688366c6cd87633b1c2e969d8ba40d69b1ad361d8e398b6b4761cc46cd8d9b0d9a5ccd208
  decide +kernel

theorem part_lrrrllrrlrlllrlll : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrlrlllrllrl : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad3669b342d9ad6136b45d88d69b34d9b05acd66b09b5a2dad10d9a6cd1b36366c1ad6366c6cd81ad3669b3435a6d605b36366c366c6cd82d9a6cd1b36366c135a6cd8d9b05ad3666cc20dad176272d1d68bac4e5c86b4d69ad0d9ad0db4760b5a6cd36686b4d66b06cd68db410
  decide +kernel

theorem part_lrrrllrrlrlllrllrr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd366c6cd82d9b3635b04d66c6cd8d9b05acd9b1b3608d6cd8d6c175a6c26b366c6cd82d6b63684366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36083b4d85d989ad66c2eb44758ba4ecd17621b3635b0d9b1b360b5a6d1b36366c135a6cd1b36366c16b6366c6cd8235a6c6cd8d9b05b3366c6cd826cd8d68d9b1b360b66c6cd8d9b040
  decide +kernel

theorem part_lrrrllrrlrlllrllr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrrllrrlrlllrllrl part_lrrrllrrlrlllrllrr

theorem part_lrrrllrrlrlllrll : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_lrrrllrrlrlllrlll part_lrrrllrrlrlllrllr

theorem part_lrrrllrrlrlllrlr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b358d6c6cd82d69b4d6c135a6cd36685b366b08d69b1b36366c16ccd9b1b3609ad366c6cd82d69acd684369b361b36366c16cda369b3609ad8d9b0d9b1b360b66b46b6366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b34d9a366c6cd820e6d85b89b5a2ec46b5a6d0bad139ad16d6886d35b42e6d135a6cd685b4d6c235a6cd1b36366c16cd635b1b3609ad366c6cd82d69ad366840d9ad16d689d8b91b35a2dad13b1721ad366c6cd835a6b4d68366b351b60b5a6cd8d9b06b4d9a6cd06b4d66b0d9b411cb9358ec5c9ac366b46d6876385b35a36b43b476082
  decide +kernel

theorem part_lrrrllrrlrlllrl : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_lrrrllrrlrlllrll part_lrrrllrrlrlllrlr

theorem part_lrrrllrrlrlllrr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6b4e968d66b0d66cd8d6c16b59b426cd6b0b6b4475a6c2ecd135acd685d6882d9b1b361d62e93b1723a5a762e4135a6c6b361b68bb135a36b45d89cb416cd8d9b0d69b1cb4d82366c6cd87668bb13ad36176623a5a758ba416cd8d68d69d2d1acd609b363668d6b45d689d8b91d98ba4eb45d882d9a6b1d8b4d6359ac10
  decide +kernel

theorem part_lrrrllrrlrlllr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrllrrlrlllrl part_lrrrllrrlrlllrr

theorem part_lrrrllrrlrlll : start.l.r.r.r.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l (by decide +kernel) part_lrrrllrrlrllll part_lrrrllrrlrlllr

theorem part_lrrrllrrlrllrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d3635b1ad82e69b4db04d9b1ad1acd6366c16d36366c6cd823666cd8d685ad69b09b34d9b1ad82d66b4d8435b1b361b35a366b41b635b0d9b1b3606b35a35a6b435a6b46b4dc5e20d9ac6cd86b4d68d69ad016cd6366c359ad1ad35a0d6c6b61b358d9ad035a6b46b35878b4ed8da179a23b169d9a2ec41b36366c35a74b46b4d6808
  decide +kernel

theorem part_lrrrllrrlrllrrll : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4ec5c8e5a79a2ec43969b36c6d82e736846d8b9369b46b635b05b369b60835a6b46b4d686b4ec5c8d69b70bb1035b635b05da6c26b366c6cd82d6b6368475a6c2ecc4d6b63685da6886b635b0d9b1b360b6c6d86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1ad86cd8d9b05ad8da366c6cd826cd8d9b0d9b1b360b66c6b61b36366c10762d3b31748d69d2d0dc6d8db05b369b426b6368d9b1b360b69a6cd8d9b046b35b1b360b5b63684da69b36366c16cd9b1ad8202
  decide +kernel

theorem part_lrrrllrrlrllrrlr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4d68d69cb435a762e46b4dce85d88366b46b35a1ad35a35a6b40db85d89ada369ad82d9ada11b369b42db1369a6cd8d9b05b35b1ad821b8d9ad82e6da1366b61ad366c16d8d9ad82369b61b36366c16e36c6b609b36366c366c6cd82d6c6cd86cd8d9b041ad371723969da6c2ec43c5c9cda2dc4739b42ec4d9b61ad8d9b05b8d9ad8202
  decide +kernel

theorem part_lrrrllrrlrllrrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.l (by decide +kernel) part_lrrrllrrlrllrrll part_lrrrllrrlrllrrlr

theorem part_lrrrllrrlrllrrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd68d9ac35a6b46b4d682d6c6cd86cd68d9ad04d69ad1acd61d8b935b63685da688ec5d2769a2eb105b36366c35a74b46b4d682366c6b61ad3968d69ad05ad3635a6b46b35826cd8d9b0e969d62e91ad3a5a0b5a6d1ad35a359ac10
  decide +kernel

theorem part_lrrrllrrlrllrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrllrrlrllrrl part_lrrrllrrlrllrrr

theorem part_lrrrllrrlrllr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r (by decide +kernel) part_lrrrllrrlrllrl part_lrrrllrrlrllrr

theorem part_lrrrllrrlrll : start.l.r.r.r.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l (by decide +kernel) part_lrrrllrrlrlll part_lrrrllrrlrllr

theorem part_lrrrllrrlrlrll : start.l.r.r.r.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86b66c1b36366c3682d9b1b361b3635a6b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361ad9b01366c6cd86b46cd8d9b0da1ad9b0d6a369b416cd8d69ad0d96b4d68366c6cd86b64366c6cd86d2d691ab66c356a08
  decide +kernel

theorem part_lrrrllrrlrlrlr : start.l.r.r.r.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3635a6b4366c6b4d68366c6cd86cd8d9ac0d9b1b361b3635a6c1b36366c356cd80b969ad1d2d396872d37172369ad85cda26d68bb105ad358d66b0d69ad1cb4e5a09acd8d66c3969b1d8b93582d9b1b361acd8d69b04366c6b4d686cb5a6b41b36366c35b21b3635a6b0da5b362356cd86ada416b4e5a39d16e2736c2dd10d69cb91cdb0b71369ada1736c20d69ad1ad39686b62e5a6e2e40f17272d1b5a2ec4e5a1b8e36d1e0b69b35a1cda1ad68db411ad363969b0d9cc5b8e3b1c208
  decide +kernel

theorem part_lrrrllrrlrlrl : start.l.r.r.r.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.l (by decide +kernel) part_lrrrllrrlrlrll part_lrrrllrrlrlrlr

theorem part_lrrrllrrlrlrr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b635b0d9b1b358369b61ad8d6c0d9b1acd686cd8d69ad06cd8d9b0d9b1b3602d9b1b361b35a359ad05ad8d6c366c6cd826b4d68d69ad0d69ad1cb4e6d17882d9ad1b3586b4d68d69ad04366c6cd86cd8d66b06cd8d9b0d9b1b3606cd8d66b0d9b1ad35a0d9b1b361b36366c05b35a359ad0d69ad1ad35a0d9b1b3586b35a359ad035a6b472d371721ad35a3969b8b906b35a35a6b435a6b46b4d6808e71b4da1b366c1ad8d9b0d9b1b360db1b61b36366c05b4da36c6b60d9b4da0d9b1b361b36366b41ad8d68d9b1b36026d8db0d9b1b360da6d1ad8d6c0d9b1b361b36366c1b36366c366c6cd80b5b1ad86cd8d9b06d368d6c6b606cd8d9ac366c6b4d68366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrllrrlrlr : start.l.r.r.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r (by decide +kernel) part_lrrrllrrlrlrl part_lrrrllrrlrlrr

theorem part_lrrrllrrlrl : start.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_lrrrllrrlrll part_lrrrllrrlrlr

theorem part_lrrrllrrlrrl : start.l.r.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d2d3a5a35a6b43669b3635a16b5a6c26cd366c6b42d66b4d846b5a6c2eb135ad361758835a6b46b4d61d62e93b345d623a5a74b40e969a9acc6cd366c6b42d66b4d84d69b3635a16ad69b08d6b4d17589d9a2eb106b33535b345d627668bac474b4e940
  decide +kernel

theorem part_lrrrllrrlrrr : start.l.r.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b366c2ec4d66b4da16b6688eb1749d9a2ec4369b46b635b05b8da6d09b36366c366c6cd682d6c6b46cd8d9b046d368d6c6cd82d9a6d36c1366c6b46b358d9b05b4d8d9b1b36083969d62e91ad35a1b362db1369b1ad8d6c173369b423673617626b35a6b42d6cd10359b3635a16b69b09acd9a6b0b5acd11d9a2eb13ad17521b36366c366c6b4d60b66c6b61b36366c1366c6cd86cd8d9b05b363668d9b1b3608d9b1ad1ad35a366b05ad36366c6cd826cd35a366c6cd82d669b36366c10758ba4eb1748e969a35a6c6cd8d9b05b34d9b1ad09ad358d9b1b360b669b34d9a11b3366c6b42d9ad36135a6cd35a16ad66880
  decide +kernel

theorem part_lrrrllrrlrr : start.l.r.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r (by decide +kernel) part_lrrrllrrlrrl part_lrrrllrrlrrr

theorem part_lrrrllrrlr : start.l.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r (by decide +kernel) part_lrrrllrrlrl part_lrrrllrrlrr

theorem part_lrrrllrrl : start.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l (by decide +kernel) part_lrrrllrrll part_lrrrllrrlr

theorem part_lrrrllrrrl : start.l.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd68d66b435b35a0d9ad1b35a1ad0d69ad1ad35a1b2d69ad06b4d68d69ad0d720d66b46b4d686cd68d66b41b35a366b0d6cd681ad35a35a6b435a6b46b4d6835a6b46b361ab5a6b4035a72e46b4d686e369b42d9b3611ad397235a6b437316bc626b6c70b5cd8db046d2d93696d880
  decide +kernel

theorem part_lrrrllrrrrl : start.l.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x72d69ad0f316ec708d69d2e90e66cda6d0d9ce05b62e4e6c6d8db05b366d086d8ec369b46b635b0738db1b602d9cd86d86d8db0d9ac6cd60da6d1ad8d6c046bb1c2d6d8e135b39c36c173366d3687360835a6b46b4d686bb1c2d763846b35a359ad0e97621cd8b6c4da6d1ad8d6c1738da6d82367385b626b635a366b1b35a0b69b1ad8d6c10d9b4da1b3706b635ac366b46cd6836c6d86b6366b0173a36c6d8366d368366b46cd686b35a35a6b41ad8d6b0d9ad1b35a0235a6cdc2db11cb4d9b4da16b70878ce71b4db06ce6c0b6c71b4da35b1ad8371b4da040
  decide +kernel

theorem part_lrrrllrrrrr : start.l.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a35a6b435a6b46b4d6835a6b46b4d686b35a35a6b40d69cb46b4ec5c86b4db17623969b39c2db106b4d68d69ad0d69ad1ad39680d69ad1ad35a1ad35a35a6b41ad35a35a6b435a6b46b4d681ad35a35a6b43969b369b42d6e11d8b93b4d1758835a6b46b4d686b4ec5c8d69ad00
  decide +kernel

theorem part_lrrrllrrrr : start.l.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r (by decide +kernel) part_lrrrllrrrrl part_lrrrllrrrrr

theorem part_lrrrllrrr : start.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r (by decide +kernel) part_lrrrllrrrl part_lrrrllrrrr

theorem part_lrrrllrr : start.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r (by decide +kernel) part_lrrrllrrl part_lrrrllrrr

theorem part_lrrrllr : start.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r (by decide +kernel) part_lrrrllrl part_lrrrllrr

theorem part_lrrrll : start.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l (by decide +kernel) part_lrrrlll part_lrrrllr

theorem part_lrrrlrll : start.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6e6722ada6d1b49ad6935a35a9152b671b61b63616cd8d69b61b0d9b1b09b2ad951b2ad9526cd8d9b0d9ad1b0b69b1b361ae9d984da13655b2a36956bb24a9156d36366c3745cec26b42d66c6c6cb535a13655b2a397495ad294d9b1b1b3616cd8d8d9b09b2ad951b2b6528a94
  decide +kernel

theorem part_lrrrlrlrll : start.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366d0da6c6b46d368366c6cd86cd8d9b06cd8d9b0d69b4da0366b1b46d26cd8d66b4369ad06b535a35a4da6b51ad35a035b46a6b4d686d336d11ce4d9b2683535a6d1ad91b4b646cb64d9b135b16c8735b0e9366b1b36371b046ad935a36535a9b2e646d8b6c4367385ad91b8a6cd8b9c6d8f04d9ce16cd9b081b4e6b60e5c8da6c6c9b368d9b068d9b26c9b36364d04d69ad1ad26b64d6a35a455b2d9b1356a8da5359ad1acd8d85ab6526b528a8
  decide +kernel

theorem part_lrrrlrlrlrlll : start.l.r.r.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d8d9366cd86cd8366c6c9b36366c0b66c6c9b363644d9b1b26cd8d14d9ad86cd86b68d9b06cd8d9b0d9b1b3605b36366c366c366cd86cd8366c6cd86cd8d9b026cd8d9b0d9b1b360d9b1b1b36360b66c6c6cd86cd8d8d84366c6c9b36366c1b3634d9b1b05b36364d9b1a26cd8d3668a6cd8d9b0d9b1b60d9b1b1b6360b66c6cd86cd8d9b06cd8da366c6d04d9b1b1b6361b36366c16cd8d8d8d99b082d9b1b361b361b36368da6d05b2b6949b2b6529b3636369b0d9b1b1ab42d95b293656a944
  decide +kernel

theorem part_lrrrlrlrlrllrl : start.l.r.r.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b35a368d69366b1ad35a1ad935c82d69b1ad26cda365a9ad04d69b46b496b4d8d692369b46d26b4d68d6914d9b1b361b535cc86cd8d9b0da6d416cd8d69ab4366c6b35826cd8d9b0d974ec26b90d9b1b361ab993573882d9acd86cb4d686cd8d69ab411b4db2369ad0d9b46d35a835a9ab51ab64d686d35a35a6cb640b5c9ae46cb9d11b2e7135b21ad35a365a8e716e272d04366c6c9b36366c16cd8d9366c6cd826cd8d92d9b1b246cd8d64d9b1a29b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6b4d61b36356b06cd8d6366c6c16cd8d8d66c366c6c6b082
  decide +kernel

theorem part_lrrrlrlrlrllrrl : start.l.r.r.r.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36369b05b36366c366c6b4da09b36366c366c6cd82d9b1b361b36366c10d9b1b361b36366c1b36366c366c6cd816cd8d9b0d9b1b360d9b1b361b366c09b36366c366c6cd8366c6d361b3635a0b66c6cd86cd8d9b06cd8d9b0d9b1b3604366c6cd86cd8d9b06cd8d9b0d9b1b3605b36366c366c6cd83669b346cd9b026cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd3668d9b1b36086cd8d9b0d9b1b360d9b1b361b360b66c6cd86cd86cd9b0d9b04d9b1b361b3635a1b36366c35a6a16cd8d9b0d9b360d9b1b361b36082
  decide +kernel

theorem part_lrrrlrlrlrllrrr : start.l.r.r.r.l.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c2d9b1b46cd84d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b1b26cd8d9b0da6d05b4d8da4da6d1ad35a08d9b1b26cd8d9b06cd8d9366c6cd816cd8d9369b46c88d9b1b1b3616cd8d8d9b09b36366c366c6cd82d9b1b361b36366c11b36364d9b1b360b66c6c9b36366c11b36364d9b1b60d9b1a6cd8da82d9b1b26cd8d442
  decide +kernel

theorem part_lrrrlrlrlrllrr : start.l.r.r.r.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_lrrrlrlrlrllrrl part_lrrrlrlrlrllrrr

theorem part_lrrrlrlrlrllr : start.l.r.r.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lrrrlrlrlrllrl part_lrrrlrlrlrllrr

theorem part_lrrrlrlrlrll : start.l.r.r.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lrrrlrlrlrlll part_lrrrlrlrlrllr

theorem part_lrrrlrlrlrlrl : start.l.r.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b34e6d82da6c6c9ada36c6c13671b25b363648d96b4d924dc7174d6d839b609b68d6c6c366cd6c0b5b1b361b36361b4d6c366c6cd811b8f0db1b361cd6c0b59b46d3616cd8d9b0d9b08369b1b26b68d6c6c16cd8d8d935b1b361b3609b36364b66c6c91ad8d9366c6c8a74d6b60e6da0b66b61b361b68d9b04d6c6cd86cd8d86d366c366c6cd816cd8d9b0d9b0d9b1b361b3608db46cd874d6c1b36366c366c6cd816cd8d9b0d9b0d9b1b1b36082dc71b61b363616cd8d69cd86c366c6c26cab6546cad94a6cd8d9b0d9b0b66c6cd86cd84d956ca8d95b2944
  decide +kernel

theorem part_lrrrlrlrlrlrrll : start.l.r.r.r.l.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrlrlrlrrlrl : start.l.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b34d9b0d8d8d9366c6cd8d9b0d86cd8da0b66b46d1b49b36366b436a6b904d9b1b496e4d8d692366c6c96d368da49366c7361b1b36366c361b36366c1b3636c761b0d9b1b3605b36366c369b64366c6cd86cda09b36366c36366c6cd86c366c6c366c6cd86c6cd8d9b0d86cd8d9b02d9ac6cd86b9e135e621b36366c35ce26bcc761046cd8d9b0d9b0d9b1b361b360b66cd686d3686cda369b504d9b1b361b4da16b4da35ce235b89ae420
  decide +kernel

theorem part_lrrrlrlrlrlrrlrr : start.l.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8e364e746d8d82d69b61b1b4d9a1b27638d8db1d86c366c6c13671b25b363648d9b1b25b363649366d8db06e7416b6366c366c6cd836c6d86cd8d9b0273a36c6c366d8db02ec71b1d3c366c6cd81b36361ad8e66c366c6cd811b63738366c6c3a6d1b635b02d9b1b361b361b36366c366c1366c6e706cd8d85b36366c366c20
  decide +kernel

theorem part_lrrrlrlrlrlrrlr : start.l.r.r.r.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlrlrlrlrrlrl part_lrrrlrlrlrlrrlrr

theorem part_lrrrlrlrlrlrrl : start.l.r.r.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_lrrrlrlrlrlrrll part_lrrrlrlrlrlrrlr

theorem part_lrrrlrlrlrlrrrl : start.l.r.r.r.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cd9cc2d99bc361b36366c13b45ad8d99b3608d69b38dd8705b3639b4d9b06dad0366c6cd826d6c2e66e386cd8d9b0436731b36366c16cd8d9b0d9b1b3609d35b30b5b346cd366c11bb0e3746e0d9b1b360b66c6cd86cd8d9b04d9b1b36366c16cd8d9b0d9b1b36083669b361b36366c16cd8d9b0d9b1b3609ad9a3669b360b669b361b36366c11b36366c6cd86cd8d9b06c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd821b36366c366c6cd82d9b1b361b36366c1359b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c102
  decide +kernel

theorem part_lrrrlrlrlrlrrrr : start.l.r.r.r.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ce36c366c6c2d9b1b3361b1b4db0d9a6cd81b36361366c6cd8db661b05b363ad1ad8d9b06c366c6cd82369c6c9ce8d6c6c16d3b0d9a6cd8369b34364ec71b1d8f0d9b1b3606cd8d8235b1b86c9b4dce0d9b1b05b3636364d9b1b361b3609b6c36364b66c6c90d9b1b34d9b0d86cd8d85b36366c366c26cd8d9b0d9b1b360b66c6cd86cd8d9b046cd366c363669b34364d9b1b361b1b36366c361b36360b66c6c6c9b36366c366d046cd8d8d9366c6cd86cd82d9b1b26cd9b0d9b04d9b1b25b3636482
  decide +kernel

theorem part_lrrrlrlrlrlrrr : start.l.r.r.r.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlrlrlrlrrrl part_lrrrlrlrlrlrrrr

theorem part_lrrrlrlrlrlrr : start.l.r.r.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlrlrlrlrrl part_lrrrlrlrlrlrrr

theorem part_lrrrlrlrlrlr : start.l.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlrlrlrlrl part_lrrrlrlrlrlrr

theorem part_lrrrlrlrlrl : start.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l (by decide +kernel) part_lrrrlrlrlrll part_lrrrlrlrlrlr

theorem part_lrrrlrlrlrrlll : start.l.r.r.r.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrlrlrrllrl : start.l.r.r.r.l.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd9a366c6e3703366c6f0dc1e36c3639ac6b6361b68e9b0135b1acd9b05ad366c366c736c37808e6b46b58d69b05ba369b366826b4d9b0db1b35b02d6c6c6cd86d35b0d9b36046d36d0d69b1b4d82d69b361ad8d8d846b58d9a6c35a6cd86cc36c6cd9a1b35a36c0b5b1b1b361b4d6c366c1b3636366c6c13669b1b6361b36366c16cd8d8d9b08736d0b784e6b586b58d9a6cd816e8da6cd9a08f1cd6c1cdb416d366cd0d9b361b360e6b61ad6366c08e6d86d36c1ba39b05b358d9a6cd83669b361b360db1b36686cd9a36c09b4db0d6c6c39b1b360b59b361b361b36361b358db0db1b040
  decide +kernel

theorem part_lrrrlrlrlrrllrrl : start.l.r.r.r.l.r.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b8ba6b584e5ba235ac6b366c16b366c366c6cd8274d6b0b5ac6b366c10db45b6366cd09e2e6d846b668d9a6b60b66c6cd86cd8d84da6cd9a16cd9a366c6cd820da6b585ad635a6cd826da2da6b5a11b34d9b0d9b1b360b669b346cd8d9b04d6b46cd366c16b4d68d9b1b36086b6359b360b59b346cd8d9b04e6b616b58d66cd82366c6cd86cd8d85b36366c366c6c26b366c366c6cd82d9b1b361b36366c1035c9ad1ba2e9ad61396e886b7135c8e6d16d8d9b3609e2e6b61078b9b44d788da6b5a16b58d69b3427368b69ad684371cd6c1736d09ad8d66cd82d66cd86cd8d9b04e9ad616b58d69b36080
  decide +kernel
