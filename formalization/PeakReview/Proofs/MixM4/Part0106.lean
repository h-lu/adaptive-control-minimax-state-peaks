module

public import PeakReview.Proofs.MixM4.Part0105

/-! Mixed root 4, leaves 2081975 through 2101565 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllrrlrllrlrllr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b4d8d9b1b360d9a6b1b36366c0d9b1b36366c1b36366c6cd80d9b1b36366c1b36366c6cd81b3366c6b43666cd8d680d9b1b361b2d91cb66c365b21b36366c366c6cd8366c6cd86cd8d9b01b36366c366c6cd8366c6cd86cb66c0d9b1b39c1b36366c1b36366c366c6cd8035b1b361d36c0d9b1b346cd8d9b06cd8d9b0d6cd81b36366c6cd8359b1b36366c06b36366c6cd835a6c6cd8d9b03671b3635a1b36366c6cd01b366c3670e66cd868d9b1b361b2d9b06cd8d9b0d96c8366c6cd86cb6472d9b0d96c86cd8d9b0d9b1b360d9b1b361b36366c01ad360
  decide +kernel

theorem part_lrrrllrrlrllrlrll : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_lrrrllrrlrllrlrlll part_lrrrllrrlrllrlrllr

theorem part_lrrrllrrlrllrlrlrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b358d99b34366b1b3366836c6d8359b1b34d9b06b36366c6cd81b36c366d80d9b1b361b36366c1b36366c361b36359b30d9b1acd981b36366c366c6cd8366c6cd86cd8d9b0359b31b34d9b06b3663666cd00d9b1b3561b4d6c0d66b1b336686b358d9a6cd06d8db06b36366c6cd8359b1b36366c0d9b61b35b01b36366c36366c366c6b3661b363666cc0d9b1b361b66c1b36366c3686b3663666cd0d66cc6ccd9a01b4d6c3740
  decide +kernel

theorem part_lrrrllrrlrllrlrlrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d68d9b1b360d9b1b346cd8d9b0366c6cd366c1b36366c6cd80d9b1b36366c1acd8d9b1b3606ce366c6b43671b3635a036cd86ce1b366c3986cd8d9b0d9b1b360d9b1b361ad06cd8d9b0d96c8d9b1b361b2d90d9b1b361b36366c1b36366c366c6cd8036c6cd874db0366c6cd86b66c1b36366c35a1acd8d9b1b360d66c6cd8d9b01b34d6366c6cd8366c6cd1ad9b0366c6cd8d9a1b36366c6cd01b366c3670d9acd868e726e30d6cd86ce1b366c346cd8d9b0d6cd8366c6cd86b6406d360
  decide +kernel

theorem part_lrrrllrrlrllrlrlr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllrrlrllrlrlrl part_lrrrllrrlrllrlrlrr

theorem part_lrrrllrrlrllrlrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrllrrlrllrlrll part_lrrrllrrlrllrlrlr

theorem part_lrrrllrrlrllrlrrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c6b42b66c6cd35a14d6b3616b59b0a35b33615ad99b0a7662bb14366c6b46cd8d9b05b363668d9b1b3609b36358d9b1b360b66c6b1b36366c11b36366366c6cd82b66c6b1b36366c14d66c6cd8d9b056b36366c6cd0a0d99b34d615b33669ac29b662d6b36146b59b0ad6b3614e95d286cd358d9b1b360d9a6b46b66c0d9b1b36366c1b36366c6cd80cd69b1b36366c16cd358d6cd826ccd9a6b0b666cd358443b315d8a6ad46ad4d5a1acd8d9b1b360b59b1b3636684d6cd3616b666c235b34d615ad99b0a7662bb3141d2ba5356a356a6c3666cd8d985b3366c6cc26d66c2db311ad66c2b5acd853b15d280
  decide +kernel

theorem part_lrrrllrrlrllrlrrrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ccd69ad0b99ad35a135acd85ad66c235acd85ad66c2762e90d9b1b346cd8d9b05b363668d9b1b3609acd98d9a6cd82d66b1b3366846cd8d98d9b1b360b66c6cc6cd8d9b04d66c6cd8d9b05b38d9b1b3420e66cd85ccd9b09d98bb311b662db313a5d21acd6366c6cd82d66b1b36366c1366c6b36616cd8d66cc2359b1b36366c16b36366c6cd826ccd9a6b0b666cd35840
  decide +kernel

theorem part_lrrrllrrlrllrlrrrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c6b42d9b1b3636684e71ad3585b38d9a6b423671b34d685b36366c6b427335a6b0b666b4d610d9b1b361b36366c1b36366c35a1acd8d9b1b360d66c6cd8d9b019b3635a366c6cd8366c6cd1b36366c0d9b1b36366c1acd8d9b1b36030d9c6cd3586cd8dad06cd9b0d9b3605b38d69ac2d9b1b34d61399b36173359b086cd8d9a35a36cd86b4366c6cd8d9b06cd8d9b1b36033669ac6cd8d9b06cd8d9a35a1b36366c6cd0d9b1b36366c060
  decide +kernel

theorem part_lrrrllrrlrllrlrrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllrrlrllrlrrrl part_lrrrllrrlrllrlrrrr

theorem part_lrrrllrrlrllrlrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllrrlrllrlrrl part_lrrrllrrlrllrlrrr

theorem part_lrrrllrrlrllrlr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrllrrlrllrlrl part_lrrrllrrlrllrlrr

theorem part_lrrrllrrlrllrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrllrrlrllrll part_lrrrllrrlrllrlr

theorem part_lrrrllrrlrllrrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrlrllrrrllll : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c35a6b46b4da0b66c6cd86cd6366c1366c6cd86b4d8d9b05b36366c366c6cd82366c6cd86b4d8d9b05b36366c359b1b3609b36366366c6cd82d9a6b1b36366c10d69b1ad36872e4d68f17272e416b4d8d69b435a6b472e4d6826cd8da6c35a6c6b4da0b66c6d361b3635a6c11ad35a35a6c36c5b62768b6c4762db13ac5d882d69ad1ad361cb93c5e23972762ec4135a6c6cd8762dc4e5c8eb176626b416b4d8d9b0e5b26b474ba4d6820
  decide +kernel

theorem part_lrrrllrrlrllrrrlllr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366cd8d9b0397272e472d35c82d9b1b361ad3968d69ad04d9b36366c1b3635b0ec76072e4d8d69b05b3636763a0d69b1ad3608d9b1b3a741cb935a35a9b05b36366c35a6b46b53609b633a743a66c35a6c6cd82d9cc6cd86b4d8d9b0439726b472e4d721b62db1397235ce16ce709d8b6c4172e4d68e5c9ae43716e26b46e70b7313c5b8826b4d8d726c39726b4762dc4e5c8335a6c6b9361ad35a396c9ad0474ba4e5d23a5d26b4366ce16cd9c26e71b0b5b3611ad9c2d9ce13b8d85ad9b082e5c9cba472e4d686b9c2dce136cd85ae708dce16e709dc6c2d738413a5d26d1ad361b59b30cd9acd984ec5da23b336616d9b1ac2764bac4174ba4d8d69b0db3585b366c2762ec476668b6ccd84ea5d8820
  decide +kernel

theorem part_lrrrllrrlrllrrrlll : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.l (by decide +kernel) part_lrrrllrrlrllrrrllll part_lrrrllrrlrllrrrlllr

theorem part_lrrrllrrlrllrrrllrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b2d9b0366c6cd86cd8d9b06cd8d9b0d9b1b36038d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361b362d9b11b2d9b0d9b16b486cd8d9b0d69ad1ad35a0d9b1b361ad35a35a6b4071b36366c366c5b35a0d9b1b361b362d690d9b1b361ad35a35a6b41b36366c35a6b46b4d680e0
  decide +kernel

theorem part_lrrrllrrlrllrrrllrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86b4d68d69ad05b36366c366b46cd682366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d69ad1ad4d6a0b66c6cd86cd68da6b504366c6cd86cd8cd69ad06cd8d9b0d9b16cd886b4da369b0e5c9cb91cb939720d69b46cd86b4e5c8d69cb901d1b36366c35a6b46b4d68366c6cd86cd8b5a6b40d69b1b4d872e4e5c8e5c9cb906b368d9b0d69cb91ad397203a0
  decide +kernel

theorem part_lrrrllrrlrllrrrllr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.r (by decide +kernel) part_lrrrllrrlrllrrrllrl part_lrrrllrrlrllrrrllrr

theorem part_lrrrllrrlrllrrrll : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_lrrrllrrlrllrrrlll part_lrrrllrrlrllrrrllr

theorem part_lrrrllrrlrllrrrlrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86b4d8d69b416cd8d9b0d66c6b4d826cd8d9b36366c0d9b1b4d83366c6cd86cd8d9b04366c6cd86cd8d9b06cd8d9b0d6cd81b36366c366c6cd8366c6cd86cd8d9b01b1b3635a6c35a6c6b4d682d9b1ad361ad3635a6c1366c6cd86cd8d69b05b36366c366c6cd820d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9a6cd86cd8d9b046cd8d9b0d9b1ad360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36086cd8d9b0d6cd8366c6cd86b43669b361b36366c1b34d9b0d9b1b36038d9b1b361b3635a6c1b36366c365b3606cd8d9b0d9b1b360d9b1b361b36366c0740
  decide +kernel

theorem part_lrrrllrrlrllrrrlrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b39c366cd81b36366c366c6cd80d9b1ad1b36367381b36366c366c6cd81ad8d68e9d1ce1ce39c0d6c6b46ce70e71ce00d9b1b361b32d9a61b36366c3665b34c1b36366c366c6cd8366c6cd86cd8d9b01b36366c35a6b46b4d68366c6cd86cd8b5a6b40d9b1b366c6cd81b3635a6c1b36366c366c6b4d8035b1b3561b636c0d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b01b36366c366c6cd8366c6cd86cd8d9b03669ad1b36367381b34d68d9b1b3601b359ac371b0d99b33661b38366c6cd86b66c1b36366c35b20d9b1b361b362d691b2d9b0d9b16b486cd8d9b0d9b1ad360d9b1b361b3635a6c01b635b0e740
  decide +kernel

theorem part_lrrrllrrlrllrrrlr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r (by decide +kernel) part_lrrrllrrlrllrrrlrl part_lrrrllrrlrllrrrlrr

theorem part_lrrrllrrlrllrrrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l (by decide +kernel) part_lrrrllrrlrllrrrll part_lrrrllrrlrllrrrlr

theorem part_lrrrllrrlrllrrrrll : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b666c2b5acd85366cad46e5a2372d17589b358d9b03a66c6cc6cd8d9b05b36366366c6cd826ccd8d9d8e874cd82d66c6cd8d9b046b36366c6cd82b666cd8d9a14d99b3635856b669ac2836cc576629d2ba51d2ba535a1b34d8d9b1b360b666c6cd8d9b04d99b3636685b3366c6cc23666cd8d9a15b3366c6b0a6b666c2b6b36140
  decide +kernel

theorem part_lrrrllrrlrllrrrrlr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b1b360ad9b1b36366c14d99b36366856ccd9b1b30a3666cd8d615ccd9a6b0a6d66c2b6cc50d9b1b361b36366c16cd8d9b0d9b1b3609b39c399b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360ad9b1b346cd8d9b05366c6b1b36366c15b34d8d9b1b360a0d9b1b36366c15b36366c6cd829ccd9a6b0ad9b34d851ad9a6c2b5b33614ecc5766286cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b346cd8d9b05b363668d9b1b3608d9b1b346cd8d9b056cd8d98d9b1b360a6ccd8d9b1b360ad99b1b36366c140
  decide +kernel

theorem part_lrrrllrrlrllrrrrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_lrrrllrrlrllrrrrll part_lrrrllrrlrllrrrrlr

theorem part_lrrrllrrlrllrrrrrl : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d6366c6ce702d69ac6cd8d9b04d66c6ce6399b05b3366c6cd08d99b3636685b3366c6cd09ad9a6c2d6ccd84366c6cdb1b606cd8d9b05b36366c366c6cd826e363636c6d8738366c6cd82d9b1b3986cd8d9b046cdb1d83b1d8730d9b1b360b66c6cd86cd8d9b04ec761b1b346cd8d9ad8db016cd8d9a366c6cd820d9b1b36366c16cd8d9b1b3609b33669ac2d9b34d611ccd9a6b0b66cd3584db3176621b36366c366c6cd82d9b1b361b36366c13669b361b36366c16ccd9a366c6cd82366c6cd86cd8d9b05b363668d9b1b3609b34d6366c6cd82d9a6c6cd8d9b040
  decide +kernel

theorem part_lrrrllrrlrllrrrrrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c6cd82d66c6cd8d9b04d69b1b36366c16b4d8d9b1b3608d9b1b36366c16cd8d9b1b3609ad36366c6cd82da6c6cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b3986cd8d9b05b36366c366c6cd820d9b1b36366c16cd8d9b1b3609b36366c6cd82d9b1b36366c11b36366c6cd82d9b1b36366c1366c6cd8d9b05b36366c6cd821b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrllrrlrllrrrrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.r.r (by decide +kernel) part_lrrrllrrlrllrrrrrl part_lrrrllrrlrllrrrrrr

theorem part_lrrrllrrlrllrrrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lrrrllrrlrllrrrrl part_lrrrllrrlrllrrrrr

theorem part_lrrrllrrlrllrrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.r (by decide +kernel) part_lrrrllrrlrllrrrl part_lrrrllrrlrllrrrr

theorem part_lrrrllrrlrllrr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrllrrlrllrrl part_lrrrllrrlrllrrr

theorem part_lrrrllrrlrllr : start.l.r.r.r.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.r (by decide +kernel) part_lrrrllrrlrllrl part_lrrrllrrlrllrr

theorem part_lrrrllrrlrll : start.l.r.r.r.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l (by decide +kernel) part_lrrrllrrlrlll part_lrrrllrrlrllr

theorem part_lrrrllrrlrlrll : start.l.r.r.r.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3635a6c35a6c6b4d8366c6b361acb664366c6cd86cd8d9b06cd3668d9b1b36039726b46d8b6c4d686e2dc4d68d9b616cdb09cb906b4d8dc5e26c39726c6d8b6c4d681b36366c366c6cd83669b346cd8d9b00d9ac6cce6616cd6366738c26cd8d9b0d6c8d9b1b361ad06d8db0d8b6c6cd616cd9ac26e2dc439b1cd86c5b363636c6c371b08d9b1a5cdb0e6d0d89b636c362d9b1b361cc4366c6b4d86b363969b06cd8d66c3596b4d802
  decide +kernel

theorem part_lrrrllrrlrlrlrl : start.l.r.r.r.l.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrlrlrlrrl : start.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cb935a39b85b6272e436c6e1b16cdb0d9b0e623665b8dc362738d2db1b61b10d9b1ad361b3635a6c1b36366c366c6b36036c6b36616d8d9ac27362db11b33668d9b1b360b59b31b34d9b04e6c6b36616d8d9ac21b358d99b34366b1b0db1b82d9a6cd86cd8d9b06ccd9a366c6cd81b6366b0dc6cd6046cdb0b9b61365c8d9ac6ccd9a16cd6359b309cdb0b9b610db1b1b361ce16b3663669b360d66cc6c39b61b60872e4d8db45b626c371726b46cd9ac2e6d84f1720d69b1e2e4d86b4d8dc5b89ad00
  decide +kernel

theorem part_lrrrllrrlrlrlrrr : start.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d8d9726b435a6c6e2dc4d6835a6c6b4d86b4d8e5c9ad0366c6cd9b1b606cd8d9b06cd8d9b0d9b1b36039b61736c272e46b4d66cc2d69acd984ec5c86e366b0b66cd84dc5b88d66cc6cd366c16cd63666cd09b366b0b673441b8b7135a366cd616cd9b09ad0e6c5b6272d1cd8d66cc2db1b3584db16e206cd9b1b60d9b1b361b3636c0d69b1ad360d9b1b3b1c1acd8d69b00
  decide +kernel

theorem part_lrrrllrrlrlrlrr : start.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrllrrlrlrlrrl part_lrrrllrrlrlrlrrr

theorem part_lrrrllrrlrlrlr : start.l.r.r.r.l.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrllrrlrlrlrl part_lrrrllrrlrlrlrr

theorem part_lrrrllrrlrlrl : start.l.r.r.r.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.l (by decide +kernel) part_lrrrllrrlrlrll part_lrrrllrrlrlrlr

theorem part_lrrrllrrlrlrrll : start.l.r.r.r.l.l.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrlrlrrlrll : start.l.r.r.r.l.l.r.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b363666cc366c6ccd9a0d9b60d9c6ccd61b363669b341b8db0366c6cd86c6cd86cd66b0d9b1b6606cd8d9b0db360d9b1b361b435b1b33661b363666cc0366c6cd61b4d6c0d99ac6d9b06ccd98d86d8e6d06cd8d9b1b360d66c6cd8d9b036c6cd6c0733718d9b1b1b58d839c9b6346cd63666cd0d99b31b01b635b0e6d0366cd85b366b09b2dc46cd8d99b30b66b1b3366139b61736c21b3636cc366c6c366c2d66cc6cd366c1acd98d86d8db061b366c366d8362db1acd61b36359b306cd86369b1b361ce16cd636359ac6c371b60c0
  decide +kernel

theorem part_lrrrllrrlrlrrlrlr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd9b0d9b60d8d9b361b366c1b0da6d8e6c1b336636366c36c735a035b1b358735a0d69b1b361cd86b4d99b30d9b1b0e6c1ad3635c9b36366c06cd6c36c0d66cc73634d9b8686cd6c3c1b3366366c6d8db0d836c60
  decide +kernel

theorem part_lrrrllrrlrlrrlrl : start.l.r.r.r.l.l.r.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.r.l.r.l (by decide +kernel) part_lrrrllrrlrlrrlrll part_lrrrllrrlrlrrlrlr

theorem part_lrrrllrrlrlrrlrrl : start.l.r.r.r.l.l.r.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x73359b0b9c6b361366cd85b366c2399b36173366c26cd9c2d9b3610d69b1b36366c1b34d636cd81b366c366cd6071acd8d9b1b360b5a6c6cd8d9b04d9b1b34d9b05b36366c6cd820d9b36173359b09b3670b66ce11b366c2e66cd84d9ce16cd9c21acd8db360d9a6b1b0d9b361b366b03366c6cd8d9b06b3635b36073359b0e71acd81836c5b626b46cd9c2d9b384d96c8736c2d9b61397236c6cd616b6359ac26d8b6c41b8b6c4d68d9b85b3709cb90db173626b46cd9b0b66cd61365b880
  decide +kernel

theorem part_lrrrllrrlrlrrlrrr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd66b0d9c6b35839b0ce71acd616ce3669ac27362d9ad84366c6c6d6361b8db066ccd6366c6cd83666cc6c36c736830d9b61b38d873619ccd9b0e66d8371b60c6d8d8d9b0dc6d82d66b1b1b58d86d8e6c1835a6c72e4d6872e4d8dc5b626b41ad3639726c39c65b2dc4d680
  decide +kernel

theorem part_lrrrllrrlrlrrlrr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrllrrlrlrrlrrl part_lrrrllrrlrlrrlrrr

theorem part_lrrrllrrlrlrrlr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrllrrlrlrrlrl part_lrrrllrrlrlrrlrr

theorem part_lrrrllrrlrlrrl : start.l.r.r.r.l.l.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.r.l (by decide +kernel) part_lrrrllrrlrlrrll part_lrrrllrrlrlrrlr

theorem part_lrrrllrrlrlrrrl : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrrlrlrrrrlll : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d99b30b66c6ccd984e6d85cdb08d99b346cd8d9b05b33668d9b1b3609cd8d66cc2db1acd984359b31b34d9b05acd98d9a6cd826cd9b0b66cd846cd366c366c6cd82d9a6cd86cd8d9b04d9ac6ccd9a16cd63666cd0836c6b3585b6359b309b62db11acd98d9a6cd82d66cc6cd366c1366cd85b366c21b363666cc366b1b0dc6d82d99b31b36366c1b3366366c6cd81b366c366cd81c0
  decide +kernel

theorem part_lrrrllrrlrlrrrrllr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b358d9a6cd0d66cc6cd366c0db1b60d9b1b36366c1acd8d9b1b3606db0e6cd80d9b1b361b66c1b36366c361b363666cd0d9ac6cd36681b36366c366c6cd8366c6cd86cd8d9b0359ac6cd366c1acd98d9b1b3600d9ac6ce55a1ad8d9b03666cc6cd8d9b06ccd98d9b1b360736c366cd81acd8d9b1b360d9a6b1b36366c0d9b361b366c06d9b0da366d0d66cc6cd366c1b336636cd80d9b1b361ad1b36366c35a1b3366366c6cd83666cc6cd8d9b006b6366c366d80
  decide +kernel

theorem part_lrrrllrrlrlrrrrll : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.l.l (by decide +kernel) part_lrrrllrrlrlrrrrlll part_lrrrllrrlrlrrrrllr

theorem part_lrrrllrrlrlrrrrlr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b366c366cd839c366cd86cd9b07383666cc6c6cd87368d9b3606ccd98db360d9a6cd1b0d9b361b366c0366c6cd68735b0369b33661b36361cd86b63666cc366c6ccd98366e06b4d9b1b360db361b1b361b366b0da6d9806cd9b0db036c5b626b46cd9b0b66cd84d96c86cdb0d9b0d8b6c6b3586d8db306ce11b8db0d8b9b616cd6c272e439b1b361b16cdac366c39c20
  decide +kernel

theorem part_lrrrllrrlrlrrrrl : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.l (by decide +kernel) part_lrrrllrrlrlrrrrll part_lrrrllrrlrlrrrrlr

theorem part_lrrrllrrlrlrrrrrll : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ce6c2d9cd84da6d1b36839c6b3585ce359ac26cd8d9b0d96b235b26b640db1b3585b6366b09b8b711acd98d9a6cd82d66cc6cd366c1371b3585b366c20e6c5cd89cb91b8d9b0b66cd84d69ad91b4d681b366c2d9b361365b2366c6ccd985b363666cc2736c2e6d840
  decide +kernel
