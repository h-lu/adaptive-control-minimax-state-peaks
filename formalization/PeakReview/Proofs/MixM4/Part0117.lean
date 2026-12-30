module

public import PeakReview.Proofs.MixM4.Part0116

/-! Mixed root 4, leaves 2297296 through 2316408 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrlllrlrrlrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad363969ad0d69ac6cb935a0d9b1ad3586b2d69ad0366c6b4d86cd8d69ac1b36366c366c6cd80b9b6173709b8b711b358d99b0b66b1acd9a1359b316cd9ac21b398b9cd84d96e23671c9cd8d9b05b39b085b8b64e5c8db1b3585b8e6c26da2db10db85b89b2e4736359b342db1b3584da6b985cdb08278b935a3a5d26b4365b89cb91ad36c2d90b969b1cb4d872e4d68db45b626b410
  decide +kernel

theorem part_lrrrlrrrlllrlrrlrrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d8e5c9ad0d69ac6cb64e5a0b66c6b4d686b3635a6b41366c6cd86b3635a6c16cd8d9b0d9b1ad3608d9cd85b689cb46cd66b0b5b344e5a1b6366b0b71b3584db616d88d99b31b36366c16b358d9a6cd09b66c2dac416e2dc4d68db16d89ad0e6d85b89e2e46b4d66cc2d9acd984ec5d209acd8d66c3969b1cb4d82d9b1b361ad3635a6c10
  decide +kernel

theorem part_lrrrlrrrlllrlrrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrlllrlrrlrrrl part_lrrrlrrrlllrlrrlrrrr

theorem part_lrrrlrrrlllrlrrlrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlrrrlllrlrrlrrl part_lrrrlrrrlllrlrrlrrr

theorem part_lrrrlrrrlllrlrrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlrrrlllrlrrlrl part_lrrrlrrrlllrlrrlrr

theorem part_lrrrlrrrlllrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlrrrlllrlrrll part_lrrrlrrrlllrlrrlr

theorem part_lrrrlrrrlllrlrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrlrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b34d9b0d9b1b360b59b346cd366c135a6ccd985b359b308d9b1b361b36366c16cd3668d9b1b3609ad3666cc2d9b336610d9b1b361b36366c16cd366c366c6cd826b3663669b360b66cc6ccd9a11b36366c366c6cd82d9b1b361b36366c13666cc6cd8d9b05b3366366c6cd820d9ac6b36685cd8d9b309b68b6c46ccd98d9b1b360b666cc6cd8d9b04dab45b5886b3663666cd82d9ac6b36684da6cd616cdb08d9b1b361b36366c16cd366c366c6cd826cb53666cc2d5a6ccd9840
  decide +kernel

theorem part_lrrrlrrrlllrlrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86cd8d9b06cd8d9b0d86cd8d9b0d9b1b360d9a6cd86cd8d9b016cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd808d9b1b361b36366c16cd8d9b0d9b1b3609b3366c366c6cd82d66cd1b34d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36086cd8d9b0d8d9b1b361b0d66cd1b34d9b06b3663669b3602d9b1b361b36366c1b36366c361b36366c366c6cd8366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlrrrlllrlrrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrlllrlrrrrl part_lrrrlrrrlllrlrrrrr

theorem part_lrrrlrrrlllrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlrrrlllrlrrrl part_lrrrlrrrlllrlrrrr

theorem part_lrrrlrrrlllrlrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlrrrlllrlrrl part_lrrrlrrrlllrlrrr

theorem part_lrrrlrrrlllrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrlllrlrl part_lrrrlrrrlllrlrr

theorem part_lrrrlrrrlllrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrlrrrlllrll part_lrrrlrrrlllrlr

theorem part_lrrrlrrrlllrrll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrrlrlll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361b66c1b36366c3686cd8d9b0d9b1b360d9a6cd86cd8d9b016cd8d9b0d9b1b360d9b1b361b2d9b0366c6cd86cd8d9b06cd8d9b0d9b1b36038366c6cd86cd8d9b05b36366c366c6cd826ccd9a366c6cd82d99b346cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36086cd8d9b0d8d9b1b361b0d99b346cd8d9b06ccd98d9b1b3602d9b1b361ad9b06cd8d9b0d686cd8d9b0d9b1b360d9b1b361b36366c060
  decide +kernel

theorem part_lrrrlrrrlllrrlrllr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d99b346cd8d9b06ccd9a366c6cd80d9b636c1b636c36c6d81b36366c1b36366d8db0366c6cd81ce36366c6c367386cd8d9b0d9b039c6c6cd8d86cd8d9b3600d9b1b361b2d91ad9b0d96c86cd8d9b0d9b1b360d9b1b361b36366c06cd8d69b0d996b4d8366c6d361b32d990d9b1b361b36366c1b36366c366c6cd80366c6cd586d36c0d9b1b361b36366c1b36366c35b3606ccd9a366c6cd83669b346cd8d9b01b36366c366c6cd8366c6cd86cd8d9b039c6c6cdc361b36366c1b36366c366c6cd80739b0e6366cd868d9b1b361b46cd8d9b0da0d9b1b361acb6646cb593596cc86cd8d9b0d9b1b360d9b1b361ad9b006d8d6c3740
  decide +kernel

theorem part_lrrrlrrrlllrrlrll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.l.l (by decide +kernel) part_lrrrlrrrlllrrlrlll part_lrrrlrrrlllrrlrllr

theorem part_lrrrlrrrlllrrlrlrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3366366c6cd83666cc6d9b039cd8736c0b66c6cd86cd8d9b05b36366c366c6cd826b3663669b360b59b31b34d9b043669b361b1b66c361b8d9ac366cd605b36366c36366c6cd86c366b1b34d9b06cd63666cd02366b1b6686cd6361b636c16ccd9a366c6cd83666cd1b66c0d9b3586cd9b026d98d8d9b0e7361cdb02d9b1b361b1b66c361cd8d66cc39b1acd9810
  decide +kernel

theorem part_lrrrlrrrlllrrlrlrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3366366c6cd83669b346cd8d9b0366cd86cd9b03669b361b36366c1b36366c366c6cd81b8d9ac36c6b3580e5c9b336636cd83666cd1b06cd8d9b0da36cd86b43669b361b36366c1b34d9b0d9b1b3600da6cd61b683669b361b66c1b36366c361b366b0dc6b3581b36366c366c6cd8366c6cd86cd8d9b039b1acd986cd8d99b301cb93669b346c6cd83666d89b36366c36cd8366c6cd86c0735b0e0
  decide +kernel

theorem part_lrrrlrrrlllrrlrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.l.r (by decide +kernel) part_lrrrlrrrlllrrlrlrl part_lrrrlrrrlllrrlrlrr

theorem part_lrrrlrrrlllrrlrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.l (by decide +kernel) part_lrrrlrrrlllrrlrll part_lrrrlrrrlllrrlrlr

theorem part_lrrrlrrrlllrrlrrlll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd366c366c6cd82d9a6cd86cd8d9b04d9ac6ccd9a16cd63666cd08d9ce1ce39c1b36366c16cd8d9cc366c6cd82738d8f1e1b0d9cc6cdc6c0b669ce361b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609acd98d9a6cd82d66cc6cd366c11b36366c366c6cd82d9b1b361b36366c1366c6ce706cd8d9b05b36366c366c6cd820
  decide +kernel

theorem part_lrrrlrrrlllrrlrrllr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8db1b61b38366c6cd82d9b1b39c1b36366c136673361b36366c16ccd9a366c6cd82366c6d86cd8e6c1b636c366d86d81b36366cd8d9b016cdb1b60db1b61b636c0d9b1b3609cd8e6c39c399b61b361e3c0d9cd8db06cd8d9b0db1b1b3602dc6e1b1ad8d6c3c706cd8d9b3639b010d9b1b361b36366c16cd8d9b0d9b1b3609b34d9b0d9b1b360b669b361b36366c11b36366cd8d9b0366c6cd82d9b1b361b36366c1366e361b36366c39b1cd81b36366c16cd9c36736370366c6cd820
  decide +kernel

theorem part_lrrrlrrrlllrrlrrll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlrrrlllrrlrrlll part_lrrrlrrrlllrrlrrllr

theorem part_lrrrlrrrlllrrlrrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6ce706cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cda70e71ce0d9b1b360b66c6ce706cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b3635a6c16cd8d9b0d9b1ad3608366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36086cd8d9b0d9b1b360d9b1b361b2d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3603366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrlllrrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlrrrlllrrlrrll part_lrrrlrrrlllrrlrrlr

theorem part_lrrrlrrrlllrrlrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36359b30b66c6b366139b85cd88d99b346cd8d9b05b33668d9b1b3609cd8d66cc2db1b3584366b1b336685b358d99b3426cd9b0b673611b34d9b0d9b1b360b669b361b36366c1366b1b336685b358d99b3420d9b3616cd9b09b8b711b358d99b342d9ac6ccd9a1366cd85b39b086cd8d66cc2d9b1acd984db16d88d99b31b36366c16ccd98d9a6cd826d8d9ac2db1b35840
  decide +kernel

theorem part_lrrrlrrrlllrrlrrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b31b36366c16ccd98d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361b36366c1b36366c361acd98d9a6cd8359b31b36366c05b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b36030d9b1b361b36366c16cd8d9b0d9b1b3609b358d99b342d66b1b34d9a11b36366c366c6cd82d9b1b361b36366c13669b361b36366c16cd366c366c6cd821b36366c36366c6cd86c366b1b336686cd63666cd02d9b1b361b36366c1b36366c3686ccd9a366c6cd83666cd1b36366c060
  decide +kernel

theorem part_lrrrlrrrlllrrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrlllrrlrrrl part_lrrrlrrrlllrrlrrrr

theorem part_lrrrlrrrlllrrlrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrlrrrlllrrlrrl part_lrrrlrrrlllrrlrrr

theorem part_lrrrlrrrlllrrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r (by decide +kernel) part_lrrrlrrrlllrrlrl part_lrrrlrrrlllrrlrr

theorem part_lrrrlrrrlllrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lrrrlrrrlllrrll part_lrrrlrrrlllrrlr

theorem part_lrrrlrrrlllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrrrrlll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6b0b66c6cd86cd8d9b04d9b1b366c6cd81b363616cd8d9b0d9b1b3608d69b1ac6b25acd8d69b0d69b1b2d909b3669b360d8d92d9b1b366c6cd81b3635a6c10d9b1b1b26cd9b0d9ac16cd8d8d9366c6cd86cd826acd63592d9b1b1b24366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d69b0d9b1ad35a0b66c6b361b3635a6c1366c6cd9b1b3606cd8d66c16cd8d9b0d9b1b36086cd8d9b0d9b1b360d9b1b361ad9b0366c6cd86cd8d9b06cd8d9b0d9b1b3603366c6b4d86cd8d9685b36366c366c6b4d826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrlllrrrrllr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad3635a6b435a6c6cb50b66c6b4d86b4d8d69ad04d9b1ad361b36365a16cd8d9b0d9b1ad3608d726b46b46cb49ad35a35a72e4366c5b26ce8b7105ad36358d64d69b1ad361ad358dc5b20d83569ac6ca6acd968d996cd21b3636364d9b361acd6071b8b64d68d94d59ac6b238366c6b4d86cd8d69b06cd8d9b0d65ad3606cd8d9b0d9b1b360d9b1b361b36366c071ad35a35a6b439726b472e4e5c835a6b46b4d6872e4d68e5c9ae40d9b1b4d86b4d8d69ad06cd8da6c366c6b4d80e86cd8d69b0d996cc8d96cd86b2d990d9b1b361b36366c1b36366c35b36038d69ad1cb935a1ce363366c6c61ad35a39726b439c6c5b370d8c1b3635a6c35a6c6cb4366c6b4d86cd8d69b01d80
  decide +kernel

theorem part_lrrrlrrrlllrrrrll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlllrrrrlll part_lrrrlrrrlllrrrrllr

theorem part_lrrrlrrrlllrrrrlrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b346cd8d9b05acd9a366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86d9b06cd8d9b0d86b366366c6cd8359b31b34d9b016cd8d9b0d9b1b0d9b1b361b66c0d9b1b361b36361b36366c366c6cd808d9a6cd86cd8d9b05b34d9b0d9b1b3609b358d99b342d9ac6ccd9a11b36366c366c6cd82d9b1b361b36366c13669b361b36366c16cd366c366c6cd821b36366c36366c6cd86c366c6ccd9a1b363666cd02d9b1b361b66c1b36366c361b33668d9b1b360d99b346cd8d9b010
  decide +kernel

theorem part_lrrrlrrrlllrrrrlrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6ccd9a1b363666cd0366c6d8db0e706cd8d9b06cd8d9ce0d9b1b3606b366366c738d8359b31b36366c0366c6cd86b46d9b0d686cd8d9b0d9b1b360d9b1b361b36366c06cd8d9b0e5b0d9b1b361ad90d9b1b361b36361b36366c366c6cd8035ac6cd686db0366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d99b34366b1b336681b36366c366c6cd8366c6cd86cd8d9b0359b31b36366c1acd98d9b1b3601b336c4d9b1b361b1b36366c360d9b1b361ad91ad9b0d6c86cd8d9b0d9b1b360d9b1b361b66c01b4d9ac3c0
  decide +kernel

theorem part_lrrrlrrrlllrrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrlllrrrrlrl part_lrrrlrrrlllrrrrlrr

theorem part_lrrrlrrrlllrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrlllrrrrll part_lrrrlrrrlllrrrrlr

theorem part_lrrrlrrrlllrrrrrllll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b36366c0d9b1b360b66c6cd86cd8d9b04d9b1b3639b0dc6c1b36366c16cd8d9ce0d9b1b3608d9b36366c1b36cd86c6cd81acd8d69b05b36366cd8d9b0366c6b4d826cd8d9b0db1b1b8d8366c6cd873366c36cd8366cc6c0d9b1b366c6cd80b66cd8e6c1b36366c367386c6d8d81b36366c10
  decide +kernel

theorem part_lrrrlrrrlllrrrrrlllr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0dc6c371b1b361cda39b0366c6cd9b1b3602d9b361b36366c39b1b606cd8d9b04d9c6c7370dc39c1b3670d9b1b361cd8dc05ce36371b86c36731b371b808dc6c6cd87339c36cd839c6c1ce3639c6c399cc6cd8d9c1ce35b1ad806cd9b1b360da6cd8d9b016cd8d9b0d9b1b1b8d8371b1b361b36373839c6c0d9b1b4d9b1b36026cd636cd8366b1b0e6d8736c0d9a6cc6cd8d9b06b4d6366c6cd81b34d9c6cd8359acd980d9b1b361b670d8d9b06cd8d9b0d9b1b361b1b34d9b0d80ce6c6c6d8d87368dc1acd8db360d9b1b0d9b3586b66b01b366c6cd8366c6cd86d9b0d8d9b010
  decide +kernel

theorem part_lrrrlrrrlllrrrrrlll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrlllrrrrrllll part_lrrrlrrrlllrrrrrlllr

theorem part_lrrrlrrrlllrrrrrllrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b366c6cd8366c6cd86d9b0d8d9b0366c6b360b66c6cd9b1b3606cd8d9b04d9b1b361b63706cd8d9b0db1b6706e3606cd8d9b36366c05b371b8366c6cd86cd8e6c0d9b1b3608da6cd8d9b06cd8d9b0d9b1b1b1b66c3606b4d68d726b419b4d9b1b360d69b36366c0d69b1cb935a09b36366c366c6cd86c6cd366c360d9b1b1b1b66c361b3636366c366c6cd86d9b00da6cd8d9b06b4d9a6cd80e4d9b1b361b38d9b0d8d9b06cd8d9b0d9b1b361b1b36366c3606cd8d69b36366c060
  decide +kernel

theorem part_lrrrlrrrlllrrrrrllrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c36366c6b61b0d9b1b361b36366c1b36366c366c6cd80d9b1ad86cd8d9b06b635b0db3606cd8d9b0d9b1b360d9b1b361b36366c035a6cd8d9b06cd8d9b0d9b1b361b1b66c360336b61b1b361b36366c36cd835b1ad86c1ad368d8da6c6c366c6ce1b36366c1ad8d6c366c6cd806b4d9b1b360d726cd8d9b01366c6cd86c6cd86cd8d9b0d9b1b360d9b1b361b66c05b36366c36366c6cd86c366c6cd86cd8d9b06cd8d9b0d9b1b36026cd8d9b0d9b1b361b1b66c360b66c6cd86cd8d9b0d8d9b1b361b046cd8d9b0d9b1b361b66c1b34d9b0d82d9b1b361b1b361b36366c366c6cd8366c6cd86d9b01366c6cd86d9b0d8d9b05b36366c366c6cd86c6d9b0d820
  decide +kernel

theorem part_lrrrlrrrlllrrrrrllrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d9a36366c369b986e360d9b1ad86c6b635a361b3670d9b1b360d9ac6b36680d9b36366c1b366c6cd80cd9b1b361b3639b06da36366c35b1b66c1cd8d81b36366cd8d9b01371b61cd86e361b358d66cd0d9ac6b366839b61cdb01b36366c369b1cd8366c6cd86cd9c36366b1b0173639b0e70e6c6d986d8d87368dc0d9cd8e6c1b36366c36c6c6cd808
  decide +kernel

theorem part_lrrrlrrrlllrrrrrllrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlrrrlllrrrrrllrrl part_lrrrlrrrlllrrrrrllrrr

theorem part_lrrrlrrrlllrrrrrllr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrlllrrrrrllrl part_lrrrlrrrlllrrrrrllrr

theorem part_lrrrlrrrlllrrrrrll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlllrrrrrlll part_lrrrlrrrlllrrrrrllr

theorem part_lrrrlrrrlllrrrrrlrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9ce0d9b1b360b66c6cd86cd8d9b04d9b36366c1b636c36c6d81b36366c16cd8d9b636c0d9b1b3608d9b63a1b39c1b36366c16cd8d9ce0d9b1b3609ad8db0d9b1ad836c6d86da36c0d9b1b366c6cd80b66d8db06d8db0db1b606cd8d9b04366c6cd86cd8d69b05b36366c366c6b4d826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d69ad1ad35a0b66c6cd86b4d68d9ad04d69b1b4d9b1b3606b4d639726b416b36366c35a6c6b4d6820
  decide +kernel

theorem part_lrrrlrrrlllrrrrrlrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd9b1b360d9b636c0d9ac6cd82d9b1b36c6d81b36366c1366c6cd8733636371b06e36366c366c6e70738d81b3635a6cd8d9b016cd9b1b360d9b1b361ad36366c0d9b1ad3608d9ad8db06d8db0db1b606cd8d9b05b36c6d8366d8db0366c6cd826cd8d9b0e66c6e70738d839c6c6cd86cd8e71ce0e71b4da035a6b46b4d9b1b3602d9b1b361b636366c1b36366c35a6c733606b4d68d69b410d69b1b3686b4d8d69ad05b36366c35a6c6b4d6826cd8da6cd8d9b0366c6b4d82d9b1b361b3635a6c11acd68d9b0d69cb91b2d90b66b46cd86b4e5a35a6b4135a6cd8d9b06b4d9b1b36072d935a39c5b216b4d8d69b36366c0e5c9ad1e2e4e5c820
  decide +kernel

theorem part_lrrrlrrrlllrrrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrlllrrrrrlrl part_lrrrlrrrlllrrrrrlrr

theorem part_lrrrlrrrlllrrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrlllrrrrrll part_lrrrlrrrlllrrrrrlr
