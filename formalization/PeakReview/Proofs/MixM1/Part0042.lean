module

public import PeakReview.Proofs.MixM1.Part0041

/-! Mixed root 1, leaves 824128 through 844069 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrlrlrllr : start.l.r.r.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b34da2d9a6c4d6c6cd616b635b08d9b1b1b26cd366c366c16b4d4d6c6cd82399ce1b39c16b4d369a2365a78b46cdb0b646cd8b6642db1b616d36c274da2e7446b4d9b0d9a6cd82d66b46b4d9a1366cd1acd9b05b36366b421ce8e70b9c6e1366b46cd686cd68d9b05b358d9ad0d9b1b35821ab539b45a6e2d0e65b273632db1904d9b1b1b26cd8d9b0d9b05b36364d9b1b3609b36364b66c6c91b36364d9b1b229b36366c366c366c6cd86cd82d9b1b361ad8d9b04d9b1b361b361b36366c366c16cd9b0d9b0d9b1b3608d9b1b361b36366c1b36366c366c6cd816cd8d8d9b0d9b1b1b36086cd369ad0b7135a6a5b2366994e6d1cda16c9ad35a35a6b60b6c6e11b35a366d0e70b5a69ad1ad104
  decide +kernel

theorem part_lrrrlrlrlrll : start.l.r.r.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lrrrlrlrlrlll part_lrrrlrlrlrllr

theorem part_lrrrlrlrlrlrl : start.l.r.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7339c2d9ce135c6a5ad348d5a4dc716e389b68d6c366b5a0b6b1ad86d36c11b362d69b16b3620d96c9b32e646ca6cb64e6c7385cd8e708d9b16cd882dc71b61b363616cd8d69cd86c366c6c26cab6546cad529b36366c366c2d9a6cd86cd84d956ca8d5a944
  decide +kernel

theorem part_lrrrlrlrlrlrrll : start.l.r.r.r.l.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrlrlrlrrlrl : start.l.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b34d9b0d8d8d9366c6cd8d9b0d86cd8da0b66c6c6c9b36366c366d04d9b1b496d3635a48d9b1b25b363649366c7361b1b36366c361b36366c1b3636c761b0d9b1b3605b36366c366c366c6cd86cd826cd8d9b0d8d9b1b361b0d9b1b0d9b1b361b1b36366c361b36366c0b66c6cd86b64d686cd8d9b0d69ad9046cd8d9b0d9b0d9b1b361b360b66cd86cd86cd8d9b04d9b1b361b4da16cd8d68d9b420
  decide +kernel

theorem part_lrrrlrlrlrlrrlrr : start.l.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8e364e746d8d82d69b61b1b4d9a1b27638d8db1d86c366c6c13671b25b363648d9b1b25b363649366d8db06e7416b6366c366c6cd836c6d86cd8d9b0273a36c6c366d8db02ec71b1d3c366c6cd81b36361ad8e66c366c6cd811b63738366c6c3a6d1b635b02d9b1b361b361b36366c366c1366c6e706cd8d85b36366c366c20
  decide +kernel

theorem part_lrrrlrlrlrlrrlr : start.l.r.r.r.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlrlrlrlrrlrl part_lrrrlrlrlrlrrlrr

theorem part_lrrrlrlrlrlrrl : start.l.r.r.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_lrrrlrlrlrlrrll part_lrrrlrlrlrlrrlr

theorem part_lrrrlrlrlrlrrrl : start.l.r.r.r.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cd9cc2d66e361b34d9b04ed16b6359b3608d69b38dd8705b3639b4d9b06dad0366c6cd826d6c2e66e386cd8d9b0436731ad366c16cd9b0d66cd8274d6cc2d6b1b35a11bb0e3746e0d9b1b360b66c6cd86cd8d9b04d9b1b36366c16cd8d9b0d9b1b3608366b46cd9a16cd68d9ad09ad8d9ac2d6c6b611b36366c6cd86b6366c1b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36086b6366b0b6c6b6136c6d85d36c2366c6cd86cd8d9b05b34d9b0d9b1b3609ad366c3669b360b59b361ad366c102
  decide +kernel

theorem part_lrrrlrlrlrlrrrr : start.l.r.r.r.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ce36c366c6c2d9b1b1b4db0d99cd81b36361366c6cd8db661b05b363b474ec1b0d9b1b3608da71b273a35b1b05b4ec3669b360da6cd0d93b1c6c763c366c6cd81b363608d69b1b26cdb0d69b05acd8d4d6cd86cd826db0d8d92d9b1b24366c6cd86cd3616b4d9b0d9b09ad366c35a6cd82d9b361acd9b046cce6c363669b34364e71ce1b1b36366c361b36360b66c6c6c9b36366c366c11b4d369b42d9a6d3684d9b1b25b3636482
  decide +kernel

theorem part_lrrrlrlrlrlrrr : start.l.r.r.r.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlrlrlrlrrrl part_lrrrlrlrlrlrrrr

theorem part_lrrrlrlrlrlrr : start.l.r.r.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlrlrlrlrrl part_lrrrlrlrlrlrrr

theorem part_lrrrlrlrlrlr : start.l.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlrlrlrlrl part_lrrrlrlrlrlrr

theorem part_lrrrlrlrlrl : start.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.l (by decide +kernel) part_lrrrlrlrlrll part_lrrrlrlrlrlr

theorem part_lrrrlrlrlrrl : start.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d66c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b36035a6b472dc4d721ad35a396c9ad06b4d635a6b4359b1ad35a06b4da35a6b435a6b1ad35a0d9b1ad35a1b3635a6b40366c6cd86cd8d9b06cd8d9b0d6b41b36366c366b4366c6cd86b41ad35a35a6b435a6b4366c6b4d686b50d69b1ad35a1b3635a6b41b3635a6b435a6b402d9b1b361b36366c1b36366c359b3606cd8d9b0d9b1b360d9b1b361b35a06cd8d69ad0d9b1ad35a0d9b1b361b36366c0d9b1ad361b36366c1b36366c35a6cd806da3369b36136c5b366c235a6b46b46cb64d5a1ad35a365b2365b26cb6404
  decide +kernel

theorem part_lrrrlrlrlrrr : start.l.r.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad358d68d66b4366c6b46cd8366c6b4d686cd8d69ad06cd8d66c366c6cd80d96a72d1cd2e6d13665ce21b2d9365a86b4d68d97389ab90d69ad0366c6b46b46cd8d8d686b4ad650b66c6c6cd86cd8d8d9b06cd8d9b0d9b1b360d9b1b361ad366c06b4d68d96c8d66b4366c6ac6cd81ad8d3666c4d56a84
  decide +kernel

theorem part_lrrrlrlrlrr : start.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlrlrlrrl part_lrrrlrlrlrrr

theorem part_lrrrlrlrlr : start.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlrlrlrl part_lrrrlrlrlrr

theorem part_lrrrlrlrl : start.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrlrlrll part_lrrrlrlrlr

theorem part_lrrrlrlrrl : start.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7666c2ecd8d9b04ecd366c13ab45d2366c6cd86cd8d86cd8d9b0d9b06cd366c3671b360d69b361b36366c06cd8db34364db1b61b36360d9b1b1b26cd8d9b0d9b01ce34e71b836c69b360d9c726cd8d068ecd156d66c368d935a6b46c8a8
  decide +kernel

theorem part_lrrrlrlrrrl : start.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab66c6c6cd82db38d9c3671b3604d6ce364d9c6cd813ce34e71b05e71a235a6d1b35a1ad3686b573135b5a235a6d2ec4365b393674e09ad6905b4d8da6c369b46d36835c9ad1aec4d686b9ad84d7235ad36709aed1026cd68da369366b1b35a1ad35a0d5b4db09ad91ad6926b9935b4e2357363b09ad66c409b35a368da4da6cd686d368365cd39b09ad691ad926bc7135b63b08d5b8e26b59ac40b69b46d26b59b135a8d6a910
  decide +kernel

theorem part_lrrrlrlrrrrl : start.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x766c6cd86ce36702f336639c738135b36366c366c6cd817666ce1ce39c08eb35a366c1766c6cd8275a6d1ac2ecd8d9b04399cc6cd8da6c1b36366c6cd86c366c6b4da06b4e66cc366c6cd86cd8d9b01ccdc70da6c6d9b0db6035a6c6cda1b6366c1ad3635a6b436c6cd681ad35a35c9ad0366c6ce36707366c363c6cd86d9b035a6d1ad36806cd8da6d0d9b1b4da0d9b1ad35a1b3635a6c0d9b1b361b36366c1b36366c366c6cd80da6d1b35a1b35a3686b4d68d69ae435a6b46b41b4d8da6c369b46d36835a6b46b4d686b4d68d69ad004
  decide +kernel

theorem part_lrrrlrlrrrrr : start.l.r.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b32da6c6d1b4da0b96cd8d9b0d9b1b4d813596cd8d8da6c13ad368d685da52366ccd8735b1b06d99b06d3686b4d68d68d69ad06e6c3760db361bb0369b46d36835a6d1ad35a1ad358d69ad01b59b0db5a0d6d36c0d9ad1b435c9ad1acd4d9ad0e5c86b4d68d6c81b4da366b4369b435a6b1ad1acd683695ad284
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
  apply Work.checked _ 0x6cd8d364d6c6c6ccd82d99b1b26ccd6366c1356c96cb648d9b1b25b3636493666ccd986b66c16b36366c3666cd826b66c3b360b56cd86b66c11b36366c369b0d99b31b360b66c6b361b36366c1366c6c6cd85b3636366c20b666c6c9b36366c16cd8d9366c6cd826ad92d96c91b36364b669a926cd366c3666cd82d69b361ad366c135b361ad9b05acd9b0d6cd82366c6cd86cd8d9b05ad8d9b0d6c6cd826cd8d8d9b0b66c6c6c413a96b649ad1b2ad9525ad92d69353655b2a48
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
  apply Work.checked _ 0x1b3366c366c6cd82d99b346cd366c1369ad16cda2366c6c6cd85b36366c366c6cd826ad35a2d6a6ad9843666c6cd85b33668d9a6cd826cd2da6b446cd8d8d9b0b5a69ad10d6b1acd9a16b4d6cc26d8b711b34d9b0d9b1b360b666b46cd8d9b04d69ad45b4d6886b5356cc35a6b660e6d1b82d9b1b361b36366c16cd366c366c6cd826b4d6c8b69ad440
  decide +kernel

theorem part_lrrrlrrrllllllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c35a6c6b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b1b3616cd8d9b0d9b1b3609b3636366c2d9b1b361b36366c10d9b1ac6cd85b36359b0d9b1ad3609b3636366c2d9b1b361b36366c11b363635a6b0b66c6c6cd84366c6cd86cd8d9b05b3635b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b3635b0d9b1b360b5a6c6cd8d9b04d9b1b361b36366c16b6368d9b1b36086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361ad3635a6b416cd8d9b0d66c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrllllllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrllllllllrl part_lrrrlrrrllllllllrr

theorem part_lrrrlrrrllllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlrrrlllllllll part_lrrrlrrrllllllllr

theorem part_lrrrlrrrlllllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9a6cd86cd8d9b04d6a6b36685ad35b308d9b1b361b36366c16cd8d9b0d9b1b3609b34d9b0d9b1b360b666cd86cd8d9b04366c6cd86cd8d9b05ad366c3669b3609ad98d66cd0b5a9ad9846cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd366c366c6cd820d66cd1b34d9b05ad98d66cd826d35a2d9b446cd8d9b0d9b1b360b66c6cd86cd8d9b04d6cc6ccd9b05ad4d66cc21b366c366cd82d6b46b6684da6b516d3688d9b1b361b36366c16cd8d9b0d9b1b3609ab663669b360b5ac6ccd9a1039b16e26b46b4d6a2da6b44e5c8736370d8b5a6b6616d35a89e2e41cb93639b45cd89ad0e71a5cda39b0d882
  decide +kernel

theorem part_lrrrlrrrlllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlrrrllllllll part_lrrrlrrrlllllllr

theorem part_lrrrlrrrllllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d6c6c2ecd135ad8da1769a23b31749d9a2ea4366c6cd86cd8d9b05b3635a366c6cd826cd8d9b0d9b1b360b66c6b61b36366c11ad8da366c6cd82da69b36366c1366c6b46cd8d9b05ad36366c6cd820ba5a762d1ad35a1b34d9b1b360b66cd8d6c1369b1b36366c16ccd9b1b3608d6cd8d6c175a6c26b366c6cd82d6b63684135b3635a175a6c26ad6a2eb44769a2eb13b345d621b36366c366c6cd82d9b1b361b36366c135a9ab6616b4d6c88d9b1ad1b36366c16b4d8d9b1b3609b335a366c6cd82d5b1b34d9b041758ba4ec5c8d69d2c359b1b34d9b05ad3666cd826d35a2d9b446ccd9b1b360b5b3635a135a6ccd985ab56a208
  decide +kernel

theorem part_lrrrlrrrllllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b4d366c6cd82d66cd8d6c1359b1b34d9b05acd99b34235b3635b05d69b09acd9b1b360b5ad8da10d9b1b361b36366c16cd8d9b0d9b1b3609b33668d9a6cd82d5b31b3366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820bb4d85d989ad6c2eb44758ba4ecd17621b3635b0d9b1b360b5a6d1b36366c135a6ad985ad35ac235a6c6cd8d9b05b34d9b1b3609b34d68d9b1b360b66c6cd366c104da6b45cda26b46b3666cd0b5ad6136c5e21b4d68b66d135a35b31b336685ad4d5b309cda2dc416e2f135a3ad176272d0e6c5b89ad1ad35a8b69ad1397208
  decide +kernel

theorem part_lrrrlrrrllllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrllllllrl part_lrrrlrrrllllllrr

theorem part_lrrrlrrrllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrlrrrlllllll part_lrrrlrrrllllllr

theorem part_lrrrlrrrlllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9366cd86cd82d9b1b26cd8d9b04d9b1b25b363648d9b1b25b363649366cd86cd86cd9b0d9b05b36366c35b1b3609b36366c366c366cd86cd82d9b1b361b36366c11b36366c366c6cd82d9b1b361b36366c1366c6c6cd85b3636366c20d9a6d35a16e26b4d4b646b4b49cda39b42d935a6b46b4d6c16cdc2366b1cda1b16b4d68b640b66c6c6b3616cd8d8d9b09b2ad951b2ad9525b3636366c2d69ac4d956aa3556a48
  decide +kernel

theorem part_lrrrlrrrlllllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8cd93669b360b669b26cd8d9b04d6c96b648d9b1b25b363649359b361ad9b05b34d9b0d66cd827663b342d6cd1d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b1b3616cd8d8d9b082d9a6c9b36366c16cd3535b1b3609ad92d5b246cd8d92d69a926ccd9b0d66cd82d69b361acd6c135b34766c16b668ecd82366c6cd86cd8d9b05ad8d9a35a6b609b3636366c2d9b1b1b36104
  decide +kernel

theorem part_lrrrlrrrlllllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ccd9b0d9b1b0b666cd1b34d9b04da6b45cda2366c6c6c96cd8d9b0d9b1b09ad352d6a6b44365a6a6ad98d9b05ace6d09b3636364b5a6a42d6b1acd985ad35b309b8b711b34d9b0d9b1b360b666b46cd8d9b04d69ad45b4d6886b663666cd0b5a9ab66139b16e2366c6cd86cd8d9b05b3366c366c6cd826b4d68b69ad104
  decide +kernel

theorem part_lrrrlrrrlllllrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d69b1b42d9b1b361b36366c1366c6cd86cd8d85b36366c366c6cd82366c6c6c96cd8d9b0d9b1b3609b3636364b66c6cd86cd8d9b04366c6c6c9b36366c366c6b3605b3636364d9b1b361b363609b36363592d9b1b1b242d9b1b361b36366c16cd8d6c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d68d9b1b360b5a6c6cd8d9b04d9b1ad86cd8d9b05ad8da366c6cd821b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86b4d8d66b05b36366c359b1b3609b36366c366c6cd82d9b1b361b36366c104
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
  apply Work.checked _ 0x6cd8d9b0d8d9b1b361b0d9b1b360b66c6b63b0d86cd8d9b04d9b1b361acd68d9ac16cd8d9b0d9b1b3608d6c6b61b1d31b361763363b19b0d9b1b3609b3636366c2d9b1b361b36366c10d9b1b1b4da16cd8d9b0d9ad1b35a09ad35a368d69ad0b59ad1b35a1ad35a39789cb9046cd8d8da6d0b69b1b1d2e935a10e66c72d86cd8d9b05b4d8d9b1b3609b36366c366c6cd82d6c6b46cd8d9b046b4d8d9b1b360b666cd8d9b04d6c6d1b36366c16d34d9b1b36086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361ad358d69ad05b36366c366c6b35a08d9b1b361b35a366b416cd8d9b0d9b1b3609b36366c35a72d1ad35a0b66c6cd86b358d9b040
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
