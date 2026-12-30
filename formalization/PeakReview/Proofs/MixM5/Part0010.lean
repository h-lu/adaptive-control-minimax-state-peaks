module

public import PeakReview.Proofs.MixM5.Part0009

/-! Mixed root 5, leaves 217002 through 238980 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrlrlrrllrrr : start.l.r.r.r.l.r.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4da35c9ad0d69ad1af135c835a6b472dd135c86e2d93745cd6b09cb7440d9b1ad3686d3635a6b41b3635a6b4365a9b8b640
  decide +kernel

theorem part_lrrrlrlrlrrllrr : start.l.r.r.r.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrlrlrlrrllrrl part_lrrrlrlrlrrllrrr

theorem part_lrrrlrlrlrrllr : start.l.r.r.r.l.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlrlrlrrllrl part_lrrrlrlrlrrllrr

theorem part_lrrrlrlrlrrll : start.l.r.r.r.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.r.l.l (by decide +kernel) part_lrrrlrlrlrrlll part_lrrrlrlrlrrllr

theorem part_lrrrlrlrlrrlr : start.l.r.r.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d69b4369b1ad35a0da6c6b4d686b4da35a6b40d9b1b361b36369b06cd8da6c366c6b4da035a6b472dd135c86b935a3974d689add106bc4d68e6d85b6359b3609e2e6d84396e89ae474d68b5b346cd35b04dd174d6cd081ad368d69ad0d69ad1ae4d6835a6b46b7135c86b4d68e5ba26b900d69ad1ad35a1ad35a35a6b41ad35a35c9ad0d9b16e2d906d3635a6d0d69ad0da6c6b4d686cb66906b935a365e26cb744365b26b6439735a26b7446cd8b9b684d69ad85b4d9ad821ce366da0b66b4d68435a6b46b935a1ad35a35ba26b906b935a3c5cd6b09add10dc5b26e8e9b36682e6db0402
  decide +kernel

theorem part_lrrrlrlrlrrl : start.l.r.r.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.r.l (by decide +kernel) part_lrrrlrlrlrrll part_lrrrlrlrlrrlr

theorem part_lrrrlrlrlrrrll : start.l.r.r.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrlrlrrrlrl : start.l.r.r.r.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9ce1b60d39b1cdc1b38d9b681b36c3635a6cd04d9a6cd8d9156cd8d9366c68a8
  decide +kernel

theorem part_lrrrlrlrlrrrlrr : start.l.r.r.r.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b2d9396da2366c5ad366c2365b626ad435a5ad35a27368b69ad6846cd8d9b0b669ad86cd846cd8b5a6b44d56aa0d726b46e8b69ad684e5cda21cb744d7236c5ad366c26e2e9ad61078b9b44e5b88da6cd9a16b5a35a6cd82736c2da6cd684374735ac178db426b6366c2d69ad1b361369ad616b58d69b36080d9b1b3616cd8d6c366c6c26d35b342d9b346cd366c11b636364d9ad86b6360b66c6c6c9b36366c366c6c11b34e9ad82da6c6c9ada366c1366c6c96cd8d921b36366c366c2d9b1b361b361359b361b36366c16cd366c366c6cd82366c6c6c9b36366c366c16cd8d8d9366cd86cd82366c6c9b36366c16cd8d9366c6cd826cd8d92d9b1b240
  decide +kernel

theorem part_lrrrlrlrlrrrlr : start.l.r.r.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlrlrlrrrlrl part_lrrrlrlrlrrrlrr

theorem part_lrrrlrlrlrrrl : start.l.r.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlrlrlrrrll part_lrrrlrlrlrrrlr

theorem part_lrrrlrlrlrrrr : start.l.r.r.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d68d6c8d69ad0d6c9ae46cb6c46b64d6a0d69ad1ad35a1ad35a35c9ad06b4d68e5ba26b90d69ad1cb6c4d7880d96d89cb744734b9b6135a6a5d35b086cb6784d96cd21b62d6c6cd84dd16d35b342366c6c96da369b09b4d8d92d9ad86b63610d9b85b34e6b609b34b66c6c9035a6b46cb646d8b646b935a365b3c2366c5b621ad92b65b4942
  decide +kernel

theorem part_lrrrlrlrlrrr : start.l.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlrlrlrrrl part_lrrrlrlrlrrrr

theorem part_lrrrlrlrlrr : start.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlrlrlrrl part_lrrrlrlrlrrr

theorem part_lrrrlrlrlr : start.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlrlrlrl part_lrrrlrlrlrr

theorem part_lrrrlrlrl : start.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrlrlrll part_lrrrlrlrlr

theorem part_lrrrlrlrrl : start.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d99b0bb36366c13b34d9b04ead1748d9b1b361b36361b36366b0da6d06cd8d9b0d9c6cd8366c6cd86cd8da6c06cd8db34364db1b61b36360d9ad1b46d26cd8d9ad0da6d01ce3939c73835b46a6b4d683671c9b4da35068ecd156d66c368d935a6b46b48a8
  decide +kernel

theorem part_lrrrlrlrrrl : start.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab66c6c6cd82db38d9c3671b3604d6ce364d9c6cd813ce34e71b05e71a235a6d1b35a1ad3686b573135b5a235a6d2ec4365b393674e09ad6905b4d8da6c369b46d36835c9ad1aec4d686b9ad84d7235ad36709aed1026cd68da369366b1b35a1ad35a0d5b4db09ad91ad6926b9935b4e2357363b09ad66c409b35a368da4da6cd686d368365cd39b09ad691ad926bc7135b63b08d5b8e26b59b3840b69b46d26b59b135a8d6a910
  decide +kernel

theorem part_lrrrlrlrrrrl : start.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x766c6cd86ce36702f336639c738135b36366c366c6cd817666ce1ce39c08eb35a366c1766c6cd8275a6d1ac2ecd8d9b04399cc6cd8da6c1b36366c6cd86c369b1ad3681ad399b30d9b1b361b36366c073371c369b1b66c36d80d69b1b3686d8d9b06b4d8d69ad0db1b35a06b4d68d726b40d9b1b38d9c1cd9b0d8f1b361b66c0d69b46b4da01b36369b4366c6d36835a6d1ad35a1ad35a35a6b40d9b1b361b36366c1b36369b0da6c6b4da0369b46cd686cd68da1ad35a35a72e435a6b46b41b4d8da6c369b46d36835a6b46b4d686b4d68d69ad004
  decide +kernel

theorem part_lrrrlrlrrrrr : start.l.r.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b32da6c6d1b4da0b96cd8d9b0d9b1b4d813596cd8d8da6c13ad368d685da52366ccd8735b1b06d99b06d3686b4d68d68d69ad06e6c3760db361bb0369b46d36835a6d1ad35a1ad35a35a6b406d66c36d6835b4db0366b46d0d726b46b35366b439721ad35a35b206d368d9ad0da6d0d69ad1ad46b4d683695ad284
  decide +kernel

theorem part_lrrrlrlrrrr : start.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlrlrrrrl part_lrrrlrlrrrrr

theorem part_lrrrlrlrrr : start.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlrlrrrl part_lrrrlrlrrrr

theorem part_lrrrlrlrr : start.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrlrlrrl part_lrrrlrlrrr

theorem part_lrrrlrlr : start.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlrlrl part_lrrrlrlrr

theorem part_lrrrlrl : start.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlrll part_lrrrlrlr

theorem part_lrrrlrrllll : start.l.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad2b594
  decide +kernel

theorem part_lrrrlrrlllrll : start.l.r.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3634d935b1b1b3360b666c6c9b3358d9b04d5b25b2d92366c6c96cd8d924d99b33661ad9b05acd8d9b0d99b3609ad9b0ecd82d5b361ad9b046cd8d9b0da6c3666cc6cd82d9b1ad361b36366c1366c6c6cd85b3636366c20b666c6c9b36366c16cd8d9366c6cd826ad92d96c91b36364b66c6c926cd366c3666cd82d69b361ad366c135b361ad9b05acd9b0d6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d8d9b0b66c6c6c413a96b649ad1b2ad9525ad92d69353655b2a48
  decide +kernel

theorem part_lrrrlrrlllrlr : start.l.r.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d2ea4e97588d68d96c9acd9b05b3364d99b3609ae90ba9752758bac46ad1b2d93666cd82d99b26cd366c13a5d484d69b1b346b66c6b0b59b3636684ecd1766688ea5d66274bac416b4d8d68d66cd8d9b05acd9b1b3609d9a6c2d6cd358476698b5b34d13ac5d6208d5ad26ad69a16ad535ab4d08
  decide +kernel

theorem part_lrrrlrrlllrl : start.l.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_lrrrlrrlllrll part_lrrrlrrlllrlr

theorem part_lrrrlrrlllrr : start.l.r.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6b4d68d66b0e9d16b53b309ad0b5d26ba46b3586b64ed342d96c9ad6c6c135a135a6c6cd874bac4d68d69ad05ad368d9a3acd16b669b09d2eb11d2ea4d68235a5ad26b35a6c16cb5a4d66b4d82365b26b6c6c16b63364d9a6cd8d826ba91b38d92d9b1b249e63b0b5b3635a1da684e99764e88da6d86d8d86e369b605b36366c366c6c366c6cd86cd8d9b026cccdb1b0b66c6c6cd8d8416b63364d9a6cd8d82d9b1b1b26b636366c6c135b25ab648d9b1b25b36364935b3635b075b1b416ccd9b1b360d6ccd609da63ac2d6cd8d1d9a11b36366c366c6c366c6cd86cd8d9b02d9b1b361b4d86cd8d9b0d9b04d9b1ad1b363616cd8d98d9b0826b4d68d692d749ad1aad5490
  decide +kernel

theorem part_lrrrlrrlllr : start.l.r.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r (by decide +kernel) part_lrrrlrrlllrl part_lrrrlrrlllrr

theorem part_lrrrlrrlll : start.l.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l (by decide +kernel) part_lrrrlrrllll part_lrrrlrrlllr

theorem part_lrrrlrrllr : start.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d2d3a5d235a36699acd6345accd69a26b435a6a69acb5a62d5ad24d435a6b46b4d61acd9b1ad0b59b34d6135acd1759a23a975274ba41ab4d35b34d85d6689d98bac474b4d40d669a6b4d1ad50
  decide +kernel

theorem part_lrrrlrrll : start.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlrrlll part_lrrrlrrllr

theorem part_lrrrlrrlr : start.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a35a35ab49ad0d749ae91ad1b2d6c62d999b358d135a0d69ad1ad35a1aec4d7235a6b41ad35a35a6b435b3345ab66c6b09d62ecd11d2e935d2035a6b46cd86b4d686b4d68d9a35a6b035acd26b6b446cb67446ce2d69b6135b21b4d8d6c366b46d0b5a6b46cd86b4d68d684e66c6d36369b05b4d8d9a35a6b46b4d682356c9ad6c685b2da4d6cd8d82366b46d1b49b636b0da6d05ad365c8d68d6c935a6b46b4d686b69c4d6c826d363692d69b1ad241ad2b5a50
  decide +kernel

theorem part_lrrrlrrl : start.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlrrll part_lrrrlrrlr

theorem part_lrrrlrrrlllllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllllllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9a6cd1b36366c16b366366c6cd82366c6c6cd85b36366c366c6cd826cd8d8d9b0b669b346cd8d9b04366c6c6cd85b36366c366c6cd826cd8d8d9b0b66c6cd86cd8d9b046cd8d8d9b0b66c6c6cd843669b361b36366c16b366366c6cd826b4d9a6cd0b5a6b35846cd8d9b0d9b1b360b669ad1b36366c1356a6cd8d9b05ad3666cd086cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b336636cd80b66c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b669b346cd8d9b040
  decide +kernel

theorem part_lrrrlrrrllllllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d69cb46b3582d9b1b361b358d9b04d9b1b361acd8d66c16cd8d9b0d9b1b3608d9b1b1b3616cd8d9b0d9b1b3609b3636366c2d9b1b361b36366c10e976272e46b91b62d6b135a172d35a35a6b436d85ba275a2f11ad9a2eb584da5d8826b4d8d635a6b0b66c6b361ad358d69ad046d36363a5b49ad0b59b1b1ad3584366c6cd86cd8d9b05b3635b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b3635b0d9b1b360b5a6c6cd8d9b04d9b1b361b36366c16b6368d9b1b36086cd8d9b0e5a6b4762e4e5a0b66c6cd86b4d635a6b04d9b1b361b36359b05b36366c366c6cd82366c6cd874b4f17235a6b416cd8d9b0d66b46cd826cd8d9b0d69b1ad360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrllllllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrllllllllrl part_lrrrlrrrllllllllrr

theorem part_lrrrlrrrllllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlrrrlllllllll part_lrrrlrrrllllllllr

theorem part_lrrrlrrrlllllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllllllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9a6cd1b36366c1356a6cd8d9b05ad3669b342366c6cd86cd8d9b05b36366c366c6cd826b358d9b1b360b5a6cd36684366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b66c05b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820d6b1b36366c16b4d9a6cd09b356a2dad11acd6366c6cd82d69b36366c135a6b3585b35a21b36366c366c6cd83669b346cd8d9b0359ac6cd8d9b06b4d82d9b1b361b36366c1b36366c366c6cd81b34d9a366c6cd8356a6d9b010
  decide +kernel

theorem part_lrrrlrrrlllllllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05ad3668d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9a6cd86cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1acd682d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820
  decide +kernel

theorem part_lrrrlrrrlllllllrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd60b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361ad35a35a6b416cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361b36366b05b36366c366c6cd826cd8d9b0d9b1acd60b66c6cd86cd8d9b046b35a35a6b435a6b472e4e5e20b66b1ad3586b35a35a6b41366c6b361ad35a35a6b416cd8d9b0d66c6b4d820
  decide +kernel

theorem part_lrrrlrrrlllllllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrrlllllllrrrl part_lrrrlrrrlllllllrrrr

theorem part_lrrrlrrrlllllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrlllllllrrl part_lrrrlrrrlllllllrrr

theorem part_lrrrlrrrlllllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrlllllllrl part_lrrrlrrrlllllllrr

theorem part_lrrrlrrrlllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlrrrllllllll part_lrrrlrrrlllllllr

theorem part_lrrrlrrrllllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x75b1b0bb344d6b63685da688ecc5d27668ba90d9b1b361b36366c16cd8d68d9b1b3609b36366c366c6cd82d9b1ad86cd8d9b046b6368d9b1b360b69a6cd8d9b04d9b1ad1b36366c16b4d8d9b1b36082e969d8b46b4d686cd366c6cd82d9b3635b04da6c6cd8d9b05b3366c6cd8235b3635b05d69b09acd9b1b360b5ad8da104d6cd8d685d69b09ab56a2eb44769a2eb13b345d621b36366c366c6cd82d9b1b361b36366c1359b31b36366c16b4d9a6cd08d9b1ad1b36366c16b4d8d9b1b3609b34d68d9b1b360b56c6cd8d9b041758ba4ec5c8d69d2c359b1b36366c16b4d9b1b3609ad356b0b66b446ccd9b1b360b5b3635a135a6ccd985ab56a208
  decide +kernel

theorem part_lrrrlrrrllllllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad359b30b66b44dad1762359b34d9a16b59ac26d68bad10d9a6cd1b36366c16b358d9b1b3609ad3666cc2d69ab511b36366c366c6cd82d9a6cd1b36366c135a6cd36685ad359b3082dad17626b475a2ec4e5a1ad3669b342d9acd6136b45d88d69b34d9b05ad359ac2735a2dad104
  decide +kernel

theorem part_lrrrlrrrllllllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b4d366c6cd82d66cd8d6c1359b1b36366c16b366c6cd8235b3635b05d69b09acd9b1b360b5ad8da10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820bb4d85d989ad66c2eb44758ba4ecd17621b3635b0d9b1b360b5a6d1b36366c135a6cd1b36366c16b4d9b1b3608d69b1b36366c16cd366c6cd826cd35a366c6cd82d9b1b36366c104
  decide +kernel

theorem part_lrrrlrrrllllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrllllllrrl part_lrrrlrrrllllllrrr

theorem part_lrrrlrrrllllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrllllllrl part_lrrrlrrrllllllrr

theorem part_lrrrlrrrllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrlrrrlllllll part_lrrrlrrrllllllr

theorem part_lrrrlrrrlllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1acd68da35a4da6b4d686b64d682d66c6b49b358d5a6b4135a6d1ad25acd8d648da6d1b496b4d636924d9b361b4d6c86cd9b0da6b505b36359ad0d9b1b35826cd68d9ad0d96e26b4369b361b2d93997320b66c6ad3586cd8d66b411b4db235a6b4366d1b4d6a0b5a6ad1ad4d686cd68d69ab64135a6b91ae46b4d685ad358d68d69ad08366c6c9b36366c16cd8d9366c6cd826cd8d92d9b1b246cd8d92d9b1b249b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6b361b36366c1b36366c366c6d816cd8d8d9b0b66c6c6cd840b66c6c6b93616b363635a6c26cab6546b4ab59525b3636366c2d9b1b1b3613655b2a3655b2a48
  decide +kernel

theorem part_lrrrlrrrlllllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b363364d9a6cd82d9a6c9b36366c135b25ad92366c6c96cd8d924d66cd86b66c16cd366c359b3609d98ecd0b5b34766c11b36366c366c6cd82d9b1b4d86cd8d9b04d9b1b1b3616cd8d8d9b082d9a6c9b36366c16cd364d6c6cd826b64b56c91b36364b66c6c926ccd9b0d66cd82d69b361acd9b04d6cd1d9b05ad9a3b3608d9b1b361b36366c16cd8d9b0d9b1b3609b3636366c2d9b1b1b36104
  decide +kernel

theorem part_lrrrlrrrlllllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6c2d9b1b361b36366c13669b346cd8d85ab58d9b1b3608d9b1b1b25b36366c366c6c26cd34d92d99b31b363610d9b1b1b26cd8d9b0d9b05b3636364d9b1b361b3609b3636364b66c6c90b669b346cd8d9b05acd6366c6cd826b4d99b30b5a6ad446cd8d9b0d9b1b360b669ad1b36366c135a9b34d9a16b4d99b3086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9a6cd1b36366c16ccd98d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6c2d9a6cd1b36366c104
  decide +kernel

theorem part_lrrrlrrrlllllrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c35a6b46d0b66c6cd86cd8d9b04d9b1b361acd8d616cd8d9b0d9b1b3608d9b1b1b25b36366c366c6cd826cd8d8d92d9b1b361b36366c10e5c9ad1b472e49ad358d66b0f17272d1d2eb44d7205acd8d8d69366c6cd86b4d8d5a09b363635a4b66c6c6b242d9b1b361b36366c16cd8d6c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d68d9b1b360b5a6c6cd8d9b04d9b1ad86cd8d9b05ad8da366c6cd821acd8d9b0d69ad1d8b935a0b66c6cd86b4d8d69ac1366c6cd86cd8d66c16cd8d9b0d9b1b3608d9b1b361d2d3968d66b416cd8d9b0d66b1b3609b36366c35a6c6b4d82d9b1b361b36366c104
  decide +kernel

theorem part_lrrrlrrrlllllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrrlllllrrrl part_lrrrlrrrlllllrrrr

theorem part_lrrrlrrrlllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrlllllrrl part_lrrrlrrrlllllrrr

theorem part_lrrrlrrrlllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrlllllrl part_lrrrlrrrlllllrr

theorem part_lrrrlrrrlllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrlrrrllllll part_lrrrlrrrlllllr

theorem part_lrrrlrrrllllrllll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllllrlllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d8d9b1b361b0d9b1b360b66c6b63b0d86cd8d9b04d9b1b361acd68d9ac16cd8d9b0d9b1b3608d6c6b61b1d31b361763363b19b0d9b1b3609b3636366c2d9b1b361b36366c10d9b1b1b4da16cd8d9b0d9ad1b35a09ad3a5d88da396da26b42d66b46cd6878b93b61788e9762766c2ed368411b3636369b42da6c6c74bb24d684399b1cb61b36366c16d36366c6cd826cd8d9b0d9b1b360b5b1ad1b36366c11ad36366c6cd82d99b36366c135b1b46cd8d9b05b4d366c6cd821b36366c366c6cd82d9b1b361b36366c1366c6cd86b4d68d69da2e416cd8d9b0d9ad1acd682366c6cd86cd68d9ad05b36366c366c6cd826cd8d9b0d69d2d1ad35a0b66c6cd86b358d9b040
  decide +kernel

theorem part_lrrrlrrrllllrlllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cda36c6d82d9d3684e66cd8db078cd9b1cd81b36366c16f18d7638366c6cd8236c6c6cd85ce8db1b609b3c35b1ad839d0d9b0b6763b06bb1d06cd8d9b0435b1b61b3616d36c35b1ad826cd8d8d9b0b66c6cd86cd8d9b046ce36366c2d9b1b1b3610db1727368d6c6b60b66d36c11b39d0b6c4da6c6cd8d9b05b36c6b6086e369b60b9b84d6c6cd86cd8d9b05b636c35b1b3608da6d1b635b05b3a6d09b3636c786c366c6cd82d6c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrllllrlllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.l.r (by decide +kernel) part_lrrrlrrrllllrlllrl part_lrrrlrrrllllrlllrr

theorem part_lrrrlrrrllllrlll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.l (by decide +kernel) part_lrrrlrrrllllrllll part_lrrrlrrrllllrlllr

theorem part_lrrrlrrrllllrllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllllrllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ccd8ec71b0d9b1b360b5b1ad86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608db1d86c6cd8db0d9b1b3606cd8d9b05ccd8f19b0d9b1b3609b36366c6cd86c366b46cd682d9b1b361b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366b1b35a0b66c6cd86cd8d9b04d9b1b35a1ad35a35a72e416cd8d9ac366b1ad35a08369b46b6366c16e36c6d826cd8d9b0d9b1b360b5b1ad86cd8d9b046d8db0d9b1b360b69b46b6366c1366c6cd86cd8d9b05b3635b0d9b1b36086cd8d9b0d9b1b360b6c6b61b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrllllrllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6dc2f13a6d1ad8d6c16cdb1b608d9b4da16d89b98de30d9b1d8e360b9b46b635b0439c6d8db05b3a6d09b36399b0d9b1b360b6c6d86cd8d9b046d3730d6c6b60b71b636c13b1c6c6d8ec361b36366c16b6399b0d9b1b360835a6dc2ec472d366d3685b708762e4e746b635b05b36c6d8239b85d89b636c366c6cd82e71b635b040
  decide +kernel

theorem part_lrrrlrrrllllrllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r (by decide +kernel) part_lrrrlrrrllllrllrrl part_lrrrlrrrllllrllrrr

theorem part_lrrrlrrrllllrllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.r (by decide +kernel) part_lrrrlrrrllllrllrl part_lrrrlrrrllllrllrr

theorem part_lrrrlrrrllllrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l (by decide +kernel) part_lrrrlrrrllllrlll part_lrrrlrrrllllrllr

theorem part_lrrrlrrrllllrlrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x74b4eb1748d69ad0d9d3685cd89ad8da366c6cd82d9a6b635b046cdb1b42f313669b36366c16b5b1b420b5a6b46b35a1cb4d6d3685e623a5a7662e904ed345d6275a6c2eb11d2d3ac5d21b3635a366c6cd82da6c6cd8d9b04d9b1ad86cd8d9b05ad8da366c6cd8235a6c6cd8d9b05acd9b1ad826b4d8d9b1b360b669b36366c105ad35a35a6b4366cd8d6c175a6c26b366c6cd82d6b635a11da6c2eb135ad8da1769a208
  decide +kernel
