module

public import PeakReview.Proofs.MixM4.Part0118

/-! Mixed root 4, leaves 2335974 through 2355586 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrllrrlrlrl : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1acd63669b342d69b336613b1748d99b31b34d9a16b358d99b309b62ec4366c6cd86cd8d9b05b34d9a366c6cd826b4d99b30b66ad446cd8d9b0d9b1b360b669b346cd8d9b04d69b336616cd99b220b66b3585b359a26b46cd99b30b66b3584e5a1b3366366c6cd82d66b1b34d9a136b45d88d99b31b36366c16ccd98d9a6cd09b5a2db104
  decide +kernel

theorem part_lrrrlrrrllrrlrlrr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b34d9a366c6cd82366c6cd86cd8d69b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1acd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820b66c6cd86cd8d9b05b36366c366c6cd826ccd98d9b1b360b666cc6cd8d9a11b36366c366c6cd82d9b1b361b36366c13666cc6cd8d9b05b3366366c6cd821b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b34d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c104
  decide +kernel

theorem part_lrrrlrrrllrrlrlr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.r (by decide +kernel) part_lrrrlrrrllrrlrlrl part_lrrrlrrrllrrlrlrr

theorem part_lrrrlrrrllrrlrl : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_lrrrlrrrllrrlrll part_lrrrlrrrllrrlrlr

theorem part_lrrrlrrrllrrlrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ccd9b1ac2d6cd3584d6b36176708ece17662792e90d9b1b361b36366c16cd8d9b0d9b1b3609b363668d9b1b360b669ac6cd8d9b046cd8d6366c6cd82d9a6c6cd8d9b04d66c6cd8d9b05b38d9b1b3420b6b3617662798ba474ba4d686cd8d6366c6cd82d9a6b1b36366c1359b1b36366c16ce3669b342359c6cd8d9b05b3366c6cd09cb669ac2d6b36104eb385d626b474b4d86b358d9a6cd0b5a6ccd984db172359c6cd366c16ccd99b3426da2ec4174b4d8d69a366b3585b35a26b46b666c2eb384e5a08
  decide +kernel

theorem part_lrrrlrrrllrrlrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9a366c6cd82d9b1ac6cd8d9b04d9b1b336616b4d99b308d66c6cd8d9b05b38d9b1b3426ccd99b30b5b33584366c6cd86cd8d9b05b36366c366c6cd826cd3668d9b1b360b666cc6cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9a6cd1b36366c16ccd98d9b1b36082d66c6cd8d9b05ace366c6cd09b359ac2d6b44733669ac2d6cd36136b36175886cd8d9b0d9b1b360b66c6cd86cd8d9b04d66b1b34d9a16b363666cc2366c6cd86cd8d9b05b363668d9b1b3609b33663669b342d66b1b3366104db17626c6d68b6c4d86b4d99b30b66b3584e5a35a6ccd985b3666cc272e4172d3639726c36b45b626c6cd68b6c4d608
  decide +kernel

theorem part_lrrrlrrrllrrlrr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.r (by decide +kernel) part_lrrrlrrrllrrlrrl part_lrrrlrrrllrrlrrr

theorem part_lrrrlrrrllrrlr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l.r (by decide +kernel) part_lrrrlrrrllrrlrl part_lrrrlrrrllrrlrr

theorem part_lrrrlrrrllrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_lrrrlrrrllrrll part_lrrrlrrrllrrlr

theorem part_lrrrlrrrllrrrllll : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllrrrlllrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b346cd8d9b05b363668d9b1b3608d9b1b346cd8d9b05b36358d9b1b3609acd8d9b1b360b59b1b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c359ad1acd682d9b1b361b36366c1366c6cd86b4d8d66c16cd8d9b0d9b1b3608366c6cd1b36366c16cd8d9a366c6cd826cd358d9b1b360b59b1b36366c11b336366c6cd82d66c6cd8d9b04d99b363661733669ac21b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrllrrrlllrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86cd8d9b06cd8d9b0e5c86cd8d9b0d9b1b360d9b1b361b36366c05b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3602366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b346cd8d9b05b363668d9b1b36086cd8d9b0e5a366c6cd86b4366c6cd86cd8d9b06cd8d9b0d9b1b3602d9b1b361b36366c1b36366c35a1b36366c366c6cd8366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlrrrllrrrlllr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlrrrllrrrlllrl part_lrrrlrrrllrrrlllrr

theorem part_lrrrlrrrllrrrlll : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrllrrrllll part_lrrrlrrrllrrrlllr

theorem part_lrrrlrrrllrrrllrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllrrrllrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1359b346cd366c16b3663666cd08d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609b33668d9b1b360b59b346cd366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820d99b346cd8d9b05b335a366c6cd826cd8d66cc2d9b1b35846cd8d9b0d9b1b360b66c6b46cd8d9b04d9a6cd1b36366c16ccd98d9a6cd821b34d9b0d9b1b360d9a6cd86d9b039b1b3586d8d9ac0b66c6cd86cd8d9b05b36366c366c6cd826cd366c366c6cd82d9a6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrllrrrllrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361ae46cd8d9b0d686cd8d9b0d9b1b360d9b1b361b36366c05b36366c366c6cd8366c6cd872e4366c6cd86cd8d9b06cd8d9b0d9b1b3602366c6b46cd8d9b06cd8d68d86b36366c6cd8359b1b36366c05ad35a366c6cd83669ad1b36366c0d9b1b36366c1b36366c6cd809b36366c35a366b4366c6cd86cd8d9b06cd8d9b0db3602d9b1b361ad1b36366c35a1b36366c366c6cd8366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlrrrllrrrllrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlrrrllrrrllrrl part_lrrrlrrrllrrrllrrr

theorem part_lrrrlrrrllrrrllr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrllrrrllrl part_lrrrlrrrllrrrllrr

theorem part_lrrrlrrrllrrrll : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.l (by decide +kernel) part_lrrrlrrrllrrrlll part_lrrrlrrrllrrrllr

theorem part_lrrrlrrrllrrrlrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d69ad0b671ad35a1366cd3616b59b08d6b3616b59b09d98bb310d9b1b361b36366c16cd8d9b0d9b1b3609b363668d9b1b360b66c6cd1b36366c11b363668d9b1b360b66c6cc6cd8d9b04d66c6cd8d9b05acd8d9b1b3608399b36173366c26b66c2d6ce11ad9b0b5b3613a5d21ad358d9b1b360b5a6c6cd8d9b04d69ac6cd8d9b05ad358d9b1b3608d69ac6cd8d9b05ad36366c6cd826ccd9b1b342d99b363661036cc5d989d2e91d2e4d686cd36366c6cd82d99b1b36366c13666cd8d9a16ccd9b1ac23666cd8d985ccd9a6b09ad66c2db3841d2e935a35a6b0d9c6cd8d9a16ccd9b1b3426b666c2d6b3611ad66c2d6b3613b3176202
  decide +kernel

theorem part_lrrrlrrrllrrrlrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllrrrlrrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b1ad0b9c6b4d684d9b34d616b59b08d6cd3616b59b09d98bcc4366c6cd86cd8d9b05b36366c366c6cd826cd3668d9b1b360b669b346cd8d9b046cd8d9a366c6cd82d9b1b346cd8d9b04d9a6c6cd8d9b05acd8d9b1b3608399b36173366c26d9c2ecc46d9c2db313a5d21ad36366c6cd82d9b1b36366c1359ac6cd366c16cd8d99b34235a6b1b36366c16cd8d9b1b3609b3366c6cd0b666cd35840
  decide +kernel

theorem part_lrrrlrrrllrrrlrrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x738d69b0b9c6b4d84e71ad35a1738d69b08e71ad361738d69b09ce35a6b42e66b4da10d9b1ad1b36366c16cd35a366c6cd826cd8d68d9b1b360b5a6b46cd8d9b046b4d68d9b1b360b5a6b46cd8d9b04d9b1ad86cd8d9b05ad35a366c6cd820e71b361738d9b09ccd9b0b99b3611ce366c2e71b361399b36173366c21acd8d9b1b360d66c6c366c6cd8d686cd8d9a6b40b66c6cd8d9b06cd8d9b1b3606cd8d9b1ad0d9b1b34d6810
  decide +kernel

theorem part_lrrrlrrrllrrrlrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrllrrrlrrrl part_lrrrlrrrllrrrlrrrr

theorem part_lrrrlrrrllrrrlrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrrllrrrlrrl part_lrrrlrrrllrrrlrrr

theorem part_lrrrlrrrllrrrlr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.r (by decide +kernel) part_lrrrlrrrllrrrlrl part_lrrrlrrrllrrrlrr

theorem part_lrrrlrrrllrrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.l (by decide +kernel) part_lrrrlrrrllrrrll part_lrrrlrrrllrrrlr

theorem part_lrrrlrrrllrrrrlll : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllrrrrllrll : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9ac6cd60b66c6cd86cd8d9b04d9b1b361acd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd1b36366c10d69b1ad35a1ad35a3969cb416cd8d9ac35a6c6b4d6826cd8d69ac359b1ad35a0b66c6b361b3635a6c11ad35a35a6b0e5c9b62ec472e4ec5d882d9ad1acd86b4e5c8d69cb904d69b1b361b62dc4e5c8e9749ad05acd8d9b0e5c9ad1cb4d6820
  decide +kernel

theorem part_lrrrlrrrllrrrrllrlr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b35a366c35a72e46b4e5c82d9b1b361ad35a35a6b41366c6cd872e4d68d69ad05b36366c35a6b46b4d82366c6cd86b4d68d5a9b05b36366c35a6b46b3609b36366c35a6c6cd82d9b1b361b36366c10e5c9cb472e4ec5c86e2dc4d97237385b9c27368b9b8416b4d68d69cb90d96c9ad1b62db13716e209ad35a371789cb90e5c9ad1cdc2db13716c82d69b1cb935a1ad35a3716c9cb411cb93b1762397272d0d9ce16e709ad39c7382d9b3611b39c2d7384d6738e705b366c20b5a72e46b4d686d8b6c4d9b3616e708db16d89ad9b0b5ce104f31749ad1ad35a1b363669b360b9c6b36684d66cd685ad9ac235b363585ad9a6b09e668bb3105d2d35a35a6c366cd616cd9b09b68b6c46d66c2ecc4eb174820
  decide +kernel

theorem part_lrrrlrrrllrrrrllrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrllrrrrllrll part_lrrrlrrrllrrrrllrlr

theorem part_lrrrlrrrllrrrrllrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361b2d9b06cd8d9b0d96c86cd8d9b0d9ad1b35a0d9b1b361b36366c05b36366c366c6cd8366c6cd86cb66c0d9b1b361b35a366b41b36366c366c6cd808
  decide +kernel

theorem part_lrrrlrrrllrrrrllrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd6366b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9ad1acd6a0b66c6cd86cd8d9b04366c6cd86b35a366b41b36366c35a5b3581b35a366b435a72e46b4e5a0d9b1b361ad35a35a6b405b36366c359ad1b35a0b66c6cd86cd68d9ac135a6b46b4d6872d39723969cb905b35a366b435a72d1ad396820
  decide +kernel

theorem part_lrrrlrrrllrrrrllrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlrrrllrrrrllrrl part_lrrrlrrrllrrrrllrrr

theorem part_lrrrlrrrllrrrrllr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrllrrrrllrl part_lrrrlrrrllrrrrllrr

theorem part_lrrrlrrrllrrrrll : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrllrrrrlll part_lrrrlrrrllrrrrllr

theorem part_lrrrlrrrllrrrrlrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllrrrrlrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d69ad05b36366c366c6b3609b36366c366c6b360b66c6cd86cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d69b0d9b1ad3582d9b1b361b3635a6c1366c6cd86cd8d9b05b36366c366c6cd820d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd821b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrllrrrrlrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361acb66c1b36366c365b21b36366c366c6cd8366c6cd86cd8d9b016cd8d9b0d9ad1b35a0d9b1b361ad2d9b0366c6cd86b4d8d69ad06cd8d9b0d9b1ad3602366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36086cd8d9b0d96c8d9b1b361b2d90d9b1b361b36366c1b36366c366c6cd80b66c6cd86cb66c1b36366c365b21b36366c366c6cd8366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlrrrllrrrrlrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrrllrrrrlrrl part_lrrrlrrrllrrrrlrrr

theorem part_lrrrlrrrllrrrrlr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrllrrrrlrl part_lrrrlrrrllrrrrlrr

theorem part_lrrrlrrrllrrrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrllrrrrll part_lrrrlrrrllrrrrlr

theorem part_lrrrlrrrllrrrrrll : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd36366c6cd82d66c6cd8d9b04d99b3636685b3366c6b08e66cd8d616b669b09b59b0bb384366c6cd86b4d8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b346cd8d9b05b34d6366c6cd820b666cd8d9a16ccd9b1ac26b59b0b5acd846b59b0b6ce13cc5d21b36366c366c6cd82d9b1b361b36366c1366c6cd1b36366c16cd8d6366c6cd82366c6b1b36366c16cd358d9b1b3609acd8d9b1b360b59c6cd8d9a104
  decide +kernel

theorem part_lrrrlrrrllrrrrrlr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd1b36366c13669ac6cd8d9b05b34d8d9b1b3608d99b1b36366c16b36366c6cd826ccd9b1b342d99b363584366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36082d6c6b1b36366c16b4d6366c6cd826b36366c6cd82d9c6cd8d9a11b38d9b1b342d99b3636684d6cd3616b59b086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b363668d9b1b360b66c6cd1b36366c104
  decide +kernel

theorem part_lrrrlrrrllrrrrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrllrrrrrll part_lrrrlrrrllrrrrrlr

theorem part_lrrrlrrrllrrrrrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b363668d9b1b3608d9b1b346cd8d9b05b36358d9b1b3609b34d8d9b1b360b59b1b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366b1b35a0b66c6cd86cd8d9b04d9b1b361ad36366c16cd8d9b0d9b1b36082d9b1b361b36366c16cd8d9a366c6cd826cd358d9b1b360b59b1b36366c11b34d8d9b1b360b59b1b36366c13666cd8d9a16ccd9a6b086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c104
  decide +kernel

theorem part_lrrrlrrrllrrrrrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d6c366c6cd82d9b1ad1b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b3635b0d9b1b3609b36366c366c6cd82d9b1b346cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36082d69b1b36366c16cd8d9b1b3609ad35a366c6cd82d69b46cd8d9b046b4d8d9b1b360b66c6cd8d9b04d69ac6cd8d9b05ad358d9b1b36086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c104
  decide +kernel

theorem part_lrrrlrrrllrrrrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrllrrrrrrl part_lrrrlrrrllrrrrrrr

theorem part_lrrrlrrrllrrrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.r (by decide +kernel) part_lrrrlrrrllrrrrrl part_lrrrlrrrllrrrrrr

theorem part_lrrrlrrrllrrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r (by decide +kernel) part_lrrrlrrrllrrrrl part_lrrrlrrrllrrrrr

theorem part_lrrrlrrrllrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r (by decide +kernel) part_lrrrlrrrllrrrl part_lrrrlrrrllrrrr

theorem part_lrrrlrrrllrr : start.l.r.r.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlrrrllrrl part_lrrrlrrrllrrr

theorem part_lrrrlrrrllr : start.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrllrl part_lrrrlrrrllrr

theorem part_lrrrlrrrll : start.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlll part_lrrrlrrrllr

theorem part_lrrrlrrrlrll : start.l.r.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b4da35a4b65ad26b46ad492b9c71b385ce38d9b1b09aad1b2ad9525b363366c6c2d5b34c4d68d956ca9252ad9b1b1b3616b49ad1b2ad525acd6359255b36364b669b24a94
  decide +kernel

theorem part_lrrrlrrrlrlrll : start.l.r.r.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlrlrlrl : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0b66c6cd1b361366c6cd86cd8d9b05b38d9b0d9b1b3608d9b1b1b26cd9b0d9b05b3636364d9b1b3986cd8d82366c6c9b36366c16ccd8d9366cd1b3609b36364b66c6c90d9b1b346cd85ae39c273366c366c6cd82da6b9846cd8d8d92d9b1b361b363613666c6c96b3663669b086b36364d9b31b360b5a736c1366c6c96ce3648366c6c96cd8d9256cd8d92d9a6c928
  decide +kernel

theorem part_lrrrlrrrlrlrlrrll : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4cb6b1939c6935a6cd86c5ad32359a6ab43996c9ccb991b366c32dad19366cc65b668c86cd8d69ad037196c9b4ca6ccb664db1d86c5ad321b3634db1ad035a6cd86c6d31b25b3636c3636c6d86c366c6c26acd4b5a6ccd846ad8cd8d92d690
  decide +kernel

theorem part_lrrrlrrrlrlrlrrlrl : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd9a6cd836364b66c6cd9b1b3606cd8d613669b361b34d9b06cd36686c96cd9b1b360d9b1b361b36366c0d9b1b08d66b1ac96ccd8d99b0d5a3648
  decide +kernel
