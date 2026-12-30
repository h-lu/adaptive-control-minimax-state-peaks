module

public import PeakReview.Proofs.MixM4.Part0117

/-! Mixed root 4, leaves 2316409 through 2335973 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrlllrrrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ccd9a366c6cd82d99b346cd8d9b04d9ac6b36685b36359b308dc6e1b1b3639b0d9b06cd8d9b3639b016cd8e6c7361b38366c6cd826cd3671b0d9b1cd8e6c36702d99ccd86cd8d9cc10d9a6cd86cd8d9b05b34d9b0d9b1b3609b3663669b360b66b1b3366846cd8d9b6370366c6cd82d9b1b361b36366c1366c6e370d86cd8d9b05b34d9b0d9b1b3608366b1b336685b358d99b3426e366b0b66cd846cd8d9b1b0d9b1b360b669b361b36366c1359b31b34d9b05b358d99b3421b33668d9b1b360b666cc6cd8d9b04e6c6b36616d8d9ac2366c6cd86cd8d9b05b36366c366c6cd826ccd9a366c6cd82d66cd1b34d9b040
  decide +kernel

theorem part_lrrrlrrrlllrrrrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c13669b361b36366c16cd366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826ce6366cd8366c6cd82d9b1b361b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820
  decide +kernel

theorem part_lrrrlrrrlllrrrrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b35b1ad81b36366c16cd8d9b0d9b1b3609b371b8366c6cd873639b0366c6cd82d9b1b39b1cd81b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820
  decide +kernel

theorem part_lrrrlrrrlllrrrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrlllrrrrrrrl part_lrrrlrrrlllrrrrrrrr

theorem part_lrrrlrrrlllrrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrlllrrrrrrl part_lrrrlrrrlllrrrrrrr

theorem part_lrrrlrrrlllrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrlrrrlllrrrrrl part_lrrrlrrrlllrrrrrr

theorem part_lrrrlrrrlllrrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlrrrlllrrrrl part_lrrrlrrrlllrrrrr

theorem part_lrrrlrrrlllrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrrlllrrrl part_lrrrlrrrlllrrrr

theorem part_lrrrlrrrlllrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlrrrlllrrl part_lrrrlrrrlllrrr

theorem part_lrrrlrrrlllr : start.l.r.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlrrrlllrl part_lrrrlrrrlllrr

theorem part_lrrrlrrrlll : start.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrllll part_lrrrlrrrlllr

theorem part_lrrrlrrrllrlllll : start.l.r.r.r.l.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7662e93a5a35a6b43669b1b36366c16b36366c6cd826ccd9b1b342e66cd8d611cb66c6b0b5b34d84dacd85d9c20b969ad1ad361b3366c6cd0b99b584d6b361759c236b385d89e4ba4135a69acc6ccd9b1b342d6cd3584ead17588eb385d989d2d05accd63ace1766274b474b4d08
  decide +kernel

theorem part_lrrrlrrrllrllllr : start.l.r.r.r.l.r.r.r.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3366c6cd0b666cd8d984d6cd3585ad66c235acd85d6709d98ba4366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd1b36366c11b363668d9b1b360b66c6b1b36366c13669b1b36366c16b36366c6cd820b5b33616b59b09d98bb11d98ba4e5a1b363668d9b1b360b66c6cc6cd8d9b04d9a6b1b36366c16b36366c6cd82359b1b36366c16b36366c6cd826ccd9b1b342d6cd3584135acd85d626b4792e9361b33663669b342d66b1b336684db1762359b1b36366c16ce3669b3426d68b6c4174ba4d8d69a35a6ccd985b359ac272d1ad99ac2d6b361397208
  decide +kernel

theorem part_lrrrlrrrllrllll : start.l.r.r.r.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_lrrrlrrrllrlllll part_lrrrlrrrllrllllr

theorem part_lrrrlrrrllrlllr : start.l.r.r.r.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9a3b31749d2d1ad35a0b669ac74b4d68d69b04d669ad34d6616b3666b08d9c6b4d8d685b33669ac26b59a2eb10
  decide +kernel

theorem part_lrrrlrrrllrlll : start.l.r.r.r.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_lrrrlrrrllrllll part_lrrrlrrrllrlllr

theorem part_lrrrlrrrllrllrll : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce366c6c2d99b3636684e5b363616b669b08e976626bc90db1b1b26cd8d9b05b3636364d9b1b346cd826ccd92d96c90b5b34d85ad66c2759c2ecc47662e93a5a1b36366c366c6cd82d9b1b346cd8d9b04d9b1ac6cd8d9b05b34d8d9b1b3608d9a6c6cd8d85acd8d9b1b3609b38d9b1b0b666cd8d9a104e5b363616b5a6c27598bac46ba4d61b636364db1b46cd82d999b26ccd369b04d96c96b5217662f24e9635a68d9a6b1b36366c16b36366c6cd826b34d9a6cd0b59b336611b3366c6c2e5b363584d6ccd1759a208
  decide +kernel

theorem part_lrrrlrrrllrllrlrl : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9a366c6cd82d9a6b1b36366c135a6ccd985b356a2359b1b36366c16ccd9b1b3426b666cc2d6ccd44366c6cd86cd8d66c16cd8d9b0d9b1b3609b33663669b342d96cc6ccd9846cd8d9b0d9b1b0b66c6cd86cd8d9b04d99b31b363616ccd98d9a6cd082d671b34d9b05b33666cd09b68bb11ad9a6b0bacd84eb17486cd8d9b0d9b1b360b669b346cd8d9b04d69b336616cd5b22366c6cd86cd8d9b05b363668d9b1b3609ab53666cc2d69b3366104
  decide +kernel

theorem part_lrrrlrrrllrllrlrr : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd1b36366c16cd8d6366c6cd82366c6b1b36366c16cd36366c6cd826b36366c6cd82d9c6cd8d9b04356a6c6cd86d99b0bace13b1748f315d29ab505b36366c3b31749cb46ad4d5a826cd8d9b0d69b1ab53582d9b1b361acd8d59b046cd8d9b0d5a9ab51ab0b66c6cd86ad4d8d9b04d9b1b361ab363616cd8d9b0d9b1b36082d9b1ac6cd8d9b05b34d6366c6cd826b36366c6cd82d9c6cd8d9b046ce366c6cd82d99b3636684e5b363585ad9a6c21b36366c35a6b46ad4d82d9b1b361ad36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd1b36366c104
  decide +kernel

theorem part_lrrrlrrrllrllrlr : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrlrrrllrllrlrl part_lrrrlrrrllrllrlrr

theorem part_lrrrlrrrllrllrl : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrlrrrllrllrll part_lrrrlrrrllrllrlr

theorem part_lrrrlrrrllrllrr : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x74ba4d68d69ac359c6cd8d9b05b3366c6cd09ccd9b1ad0b5b34d846b669b0b6b3613b385d9882d69ac6b361ad9a6b0b5acd84eb385d988ecc5e49d2d04d69a6cc6b669ac2dacd84ead17588ecc5e49d2c16ccd63b31749d2c6b4d08d9a6c798ba4e968d69ad05acd8d69ad1acd09b335a69acc2d66b4cd610
  decide +kernel

theorem part_lrrrlrrrllrllr : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrlrrrllrllrl part_lrrrlrrrllrllrr

theorem part_lrrrlrrrllrll : start.l.r.r.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrlrrrllrlll part_lrrrlrrrllrllr

theorem part_lrrrlrrrllrlrlll : start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ce366c6cd0b671b3636684e5b34d616b669b08d6b3616b6c27662ecc4366c6cd86cb66c16cd8d9b0d9689b36366c366c6cd82d9b1b346cd8d9b046cd8d98d62d9b1ac6c4d99b1b36366c16b3636cd820d99b3636616ccd89ad66c2d6b3611b662db13a5d21b36366c3968db361ab43669b1b36366c1b34d8d9b1b3602d9a6c6c5b3626ccdb342d99b1036b385b662798ba474ba4d686cd8d6366c6cd82d9a6b1b36366c1359b1b36366c16ce366c6cd823666cd8d9a16ccd9b1b3426b669b0b5b336107662f313968d69ad0d66c6cd8d9b05acd8d9b1b3609b3366c6b0b99b34d611ad9a6b0b5b34d84ece1766202
  decide +kernel

theorem part_lrrrlrrrllrlrllrl : start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllrlrllrrl : start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b34d8d9b1b360b59b1b36366c13666cd8d9a16ccd9b1ac2399b363585ad9a6b09b59b0bb384366c6cd86b4d6359b05b36366c359b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cc6cd8d9b05b34d6366c6cd820d99b3636685b3366c6cc26b666c2d6b3611ad66c2d6b3613cc5d21b36366c366c6cd82d9b1b361b36366c1366c6cd1b36366c16cd8d98d9b1b3608d9b1b31b36366c16cd8d6366c6cd826b36366c6cd82d66c6cd8d9b040
  decide +kernel

theorem part_lrrrlrrrllrlrllrrr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd1b36366c16cd8d98d9b1b3608d9b1ac6cd8d9b05b34d6366c6cd826b36366c6cd82d9c6cd8d9a10d9b1b361b36366c1b36366c396cd81b36366c366c6cd8366c6cd86cd8d9b016cd8d9b0d9b1b360b66c6cd86cb66c1366c6cd86cd8d9b05b36366c366c6cd820d9b1b346cd8d9b05b363668d6cd826cd36366c6cd82d99b1b36366c11b336366c6cd82d99b1b66c13666cd8d616ccd9b1ac21b36366c396cd8366c6cd872e50d9b1b361b36366c1b36366c366c6cd80b66c6cd872d9b06cd8d9b0e5721b363668d9b1b360d9b1b346cd8d9b010
  decide +kernel

theorem part_lrrrlrrrllrlrllrr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.l.r.r (by decide +kernel) part_lrrrlrrrllrlrllrrl part_lrrrlrrrllrlrllrrr

theorem part_lrrrlrrrllrlrllr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_lrrrlrrrllrlrllrl part_lrrrlrrrllrlrllrr

theorem part_lrrrlrrrllrlrll : start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.l (by decide +kernel) part_lrrrlrrrllrlrlll part_lrrrlrrrllrlrllr

theorem part_lrrrlrrrllrlrlr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b662db313a5d23a5c9ad0d9a6c6cd8d9b05b33636cd826ccd9b1b30b666cd8d611b3366c6b0b666d6136b385b67082f317989ad1ad35a1acd8d9b1b342d66c6c4d6cd3616b666c235b616b627662ecc4135a6b46b4d8733669ac2d6cd3613b385d988ecc5d989d2e416b4d8d9b0d6b3616d989d2e91d2e935a08d69b1b361b70b6c4f25d23969ad05ad36366c3b176274b91ad35a09b34d63a5a6b46b4d82d9a6c6b4d6366c10
  decide +kernel

theorem part_lrrrlrrrllrlrl : start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r.l (by decide +kernel) part_lrrrlrrrllrlrll part_lrrrlrrrllrlrlr

theorem part_lrrrlrrrllrlrrlll : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd36366c6c2d99b1b36366c1359c6cd8d85b3366c6cd08d6c96b6709e4bb310d9b1b26cd8d5a9b05b3636364db1b361acd826cd8d92d99b242d9c6cd8d9a16ccd9b1b34272d9b1ac2d6cd3611ad66c2db384ecc5e621b36366c366c6cd82d9b1b361b2d1366c6cd86cd8d9b05b363668d9b1b3608d9b1b346cd8d85b36358d89b34d8d9b1b0b59b1b36366c104
  decide +kernel

theorem part_lrrrlrrrllrlrrllr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b363668d9b1b0b66c6cd1b36366c1366c6c6cd8d85b34d8d9b1b3608d96c9b3366c16b64d6cd82359b1ab526cd8d96a5ac85b636364db1b61ab4d826cd8d2d9c6c90b66c6b1b36366c16cd358db3609acd8d9b1b360b59c6cd8d9b046ccd9b1ac2d99b6135b34d85ad66c21b36366c36696c8b66c6cd86b2d91366c6cd86cd8d9b05b36366c365b3608d9b1b361b2c5b36366c39626cd8d9a366c6c2d9b1b346b104
  decide +kernel

theorem part_lrrrlrrrllrlrrll : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrlrrrllrlrrlll part_lrrrlrrrllrlrrllr

theorem part_lrrrlrrrllrlrrlrl : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllrlrrlrrll : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b346cd8d9b04d9b1ac6cd8d9b05b34d8d9b1b3608d99b1b36366c16b36366c6cd826ccd9b1b342d99b3635843569b1b361d8bb13a5d2395a9ad416cd8d9b0e5c9ad1ab535a09b36366c3a5c9ad1ab5360b66c6cd86b4d63566c11b36366c356a6ac6cd82d9b1b361ab36366c1366c6cd86cd8d9b05b36366c366c6cd820
  decide +kernel

theorem part_lrrrlrrrllrlrrlrrlr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d66c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b363668d9b1b3608d9b1b346cd8d9b05b36358d9b1b3609b34d8d9b1b360b59b1b36366c10e95a9ad46ad4d5873369b0b99b384d6cd8e616b5a6c236ce15d98a7662bc9416ad4d6a359b0d7385b9c26e668bb311e62bc94e972826ad4d8d9b0d6cd3616d66c27662ecc47662ba53a56a0b566c6cd87662ecc4e9748e95a9ab5046cd8d9b0e95d29ab51b2b542d9b1b361ab5356a3569ac1366c6cd86ad4d5a8d585b36366c356a6ac6cd820
  decide +kernel

theorem part_lrrrlrrrllrlrrlrrl : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlrrrllrlrrlrrll part_lrrrlrrrllrlrrlrrlr

theorem part_lrrrlrrrllrlrrlrrrl : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36358d9b1b360b66c6b1b36366c10d9b1b361b36366d06cd8d9b0d96cd81b36366c35a6b46ad4d6a0d9b1b361acd68d5a6b5016cd8d9b0d9ab46cd5a0b66c6cd86d2da44d9b1b361ab5356a3569b05b36366c356a6ad1acd820
  decide +kernel

theorem part_lrrrlrrrllrlrrlrrrr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86ad4d5a366c16cd8d9b0d66c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd1b36366c10d9b46cd61ad35a356a6b505b36366c359ad1ad35a826ad4e5a8d5a9ab50e5c9b62db11cae536c5d8a0b56a6b51ab5356872d3972395a9cb9411b3568d9b0d5a9ab51aad942d9ac6cd86ad4d5a8d5a6ad413569b1b361cae53a574a3656ca16cd8d9b0e5729cad46ad4d5a820
  decide +kernel

theorem part_lrrrlrrrllrlrrlrrr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrllrlrrlrrrl part_lrrrlrrrllrlrrlrrrr

theorem part_lrrrlrrrllrlrrlrr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlrrrllrlrrlrrl part_lrrrlrrrllrlrrlrrr

theorem part_lrrrlrrrllrlrrlr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlrrrllrlrrlrl part_lrrrlrrrllrlrrlrr

theorem part_lrrrlrrrllrlrrl : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlrrrllrlrrll part_lrrrlrrrllrlrrlr

theorem part_lrrrlrrrllrlrrrl : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cb4d68d69b0d99b363585ccd89ad69b0b5acd84764ba4f25d20b5a6b46b361cb62d6c4db385b623a5d272d04d69ac6cd1ad670b6ce13b317923a5a6b416b3635a3cc5d274b91ad35a08
  decide +kernel

theorem part_lrrrlrrrllrlrrrr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ccd9b1ac2d99b363584d6b3616b59b08db316d989d2e90d9b1b361b36366c16cd8d9b0d9b1b3609b363668d9b1b360b66c6b1b36366c11b34d8d9b1b360b669b1b36366c1359c6cd8d9b05b3366c6cd082d6cd3616b59b09d98bb311e62f24e5a1b363668d9b1b360b66c6cd1ad9b04d9a6c6cd8d9b05b336366c6cd82359b1b36366c16b3636cd09b3366c6b0b99b34d6104dace17662798ba474b935a1b36358d9b1b360b669ac6cd8d9b04d66c6cd8d9b05b38d9b1b3608d99b3636685b3366c6b09ad9a6b0b5b34d841798ba4d68d69ad0d66c6cd8d9b05b38d9b1b3426ccd9b1ac2d6cd35846b669b0b5acd84ece1766208
  decide +kernel

theorem part_lrrrlrrrllrlrrr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlrrrllrlrrrl part_lrrrlrrrllrlrrrr

theorem part_lrrrlrrrllrlrr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrlrrrllrlrrl part_lrrrlrrrllrlrrr

theorem part_lrrrlrrrllrlr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrlrrrllrlrl part_lrrrlrrrllrlrr

theorem part_lrrrlrrrllrl : start.l.r.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrllrll part_lrrrlrrrllrlr

theorem part_lrrrlrrrllrrllll : start.l.r.r.r.l.r.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd1b36366c1359ac6cd36616b4d99b308d9a6b1b36366c16b36366c6cd826ce3669b342d99b336610d9b1b361b36366c16cd8d9b0d9b1b3609b34d9a366c6cd82d99b31b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b34d9a366c6cd820b669ac6cd8d9b05acd8d9b1b3609b359ac2d9acd11b3366c6cd0b666cd3584d6b3616d67086cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b31b3636685acd63669b342366c6cd86cd8d9b05b36366c366c6cd826ccd98d9b1b360b666b1b34d9a104dad16d89b1b35a2db13586b4d99b30b5a6ccd984e5c8d66b1b336616b4d99b309d8b905cb9363b1726c366ad16d689ac6cd66b0b66b44d608
  decide +kernel

theorem part_lrrrlrrrllrrlllr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6ccd9b0d9b1b360b59b346cd366c135a6b36616cd9ac2366c6cd86cd8d9b05b34d9a366c6cd826b4d99b30b66ccd9843669b361b36366c16ccd9b0d9b1b3609b358d99b342d9ac6b36611b36366c366c6cd82d9b1b361b36366c13666cc6cd8d9b05b3366366c6cd820d9ac6b36685b358d66cc26cda2db11b3366366c6cd82d99b31b36366c1366b45b5a21acd98d99b34366b1b66839b61cd82d9b1b361b36366c16cd366c366c6cd826b358d9a6cc2d69b33661039726c72e4d86ce6a2db44d6366b3585ad689ac1ad3635a6c3c5e26c6d8bb13602
  decide +kernel

theorem part_lrrrlrrrllrrlll : start.l.r.r.r.l.r.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l.l.l (by decide +kernel) part_lrrrlrrrllrrllll part_lrrrlrrrllrrlllr

theorem part_lrrrlrrrllrrllr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd99ac2d6b3613b1723b317989d2d0d9a6cc6cd8d9b05b3366366c6cd826cd66b0b66b446cd358d9b1b360b59b1b36366c1366b3585b35a20bb317626b474b4d686b358d9a6cd0b59b1b3366136c5d88d99b34d9a1733669ac26d8bb104d66c6b4d872d3639726c16cd8d9a35a6c6b4d823a5c9ad1ad361b38d9b1b342d99b363584d6ccd85b59b08d6b3616d6709d98ba416b4d8d9b0d6b3616b59b09d62e91d98ba4d6826b34d98ec5c9b1d2e4d82d99ac6b4d8d69a10
  decide +kernel

theorem part_lrrrlrrrllrrll : start.l.r.r.r.l.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l.l (by decide +kernel) part_lrrrlrrrllrrlll part_lrrrlrrrllrrllr

theorem part_lrrrlrrrllrrlrlll : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ccd98d9b1b360b666cc6cd36684dad16d88d99b31b36366c16ccd98d9b1b3609b356a2dad10d9b1b361b36366c16cd8d9b0d9b1b3609ab53666cc2d69b336611b36366c366c6cd82d9b1b361b36366c1365b26ccd985ab53666cc20b5a6ccd985b3666cc272e46b358d99b30b5a6ccd984ec5c86cd3668d9b1b360b666cc6cd8d9b04d9ab516d688d9a6cd1b36366c16ccd98d9b1b3609b356a2d9ad104
  decide +kernel

theorem part_lrrrlrrrllrrlrllrl : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9a6cd1b36366c16ccd98d9b1b3608d9b1b361b36366c16cd8d9a366c6cd826cd8d9a366c6cd82d9a6b1b36366c10d9b1acd86b363969b05b36366c366c6b4d826cd8d9b0d9b1b360b66c6cd86cd8d9b046b4d8d9b0e5c9b1cb9360b66c6cd86b4d8d69b04d9b1b361b36366c16cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrllrrlrllrr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c35a6c6b4d82d9b1b361ad3635a6c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86b4d8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b0439726c72e4d86cb935a3673616da272d05ad3635a6c35a6b46e2f135a09b36366c366c6cd82d9b1b361b36366c11d8b9358d69ad0d9b33585b359ac272e46b666b0b5acd6139720b5a6c6b4d86d68b6c4d68eb45d89ad04d9b1b361acd8d66c16cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrllrrlrllr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.l.r (by decide +kernel) part_lrrrlrrrllrrlrllrl part_lrrrlrrrllrrlrllrr

theorem part_lrrrlrrrllrrlrll : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.l (by decide +kernel) part_lrrrlrrrllrrlrlll part_lrrrlrrrllrrlrllr
