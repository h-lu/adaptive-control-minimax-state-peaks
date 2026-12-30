module

public import PeakReview.Proofs.MixM1.Part0042

/-! Mixed root 1, leaves 844070 through 863445 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrllllrllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x73363b1c6c366c6cd82d6c6b61b36366c1366c6cd86cd8d9b05b36366c366c6cd8236c761b1b3636c366c6cd81b36366c173363c66c366c6cd826cd8d9b1b361b0d9b1b35a0b66c6cd86cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b35a0b66c6cd86cd8d9b04d9b1b361b36359b05b36366c366c6cd820da6d1ad8d9b05b8db1b609b36366c366c6cd82d6c6b61b36366c11b636c366c6cd82da6d1ad8d9b04d9b1b361b36366c16cd8d6c366c6cd821b36366c366c6cd82da6b61b36366c135a6cd86cd366c16cd9b0d66cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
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

theorem part_lrrrlrrrllllrlrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad36c5e23969e9b0bb10f169b8db1ad82d9b4da11b62f1369b46b6366c16e36c6d820b5a6b46b4d686b4ec5c8d69b9d0bb104d9ad8d6c1769b426ccd9b1b360b5ad8d68475a6d0bb3135ad8d685da6886b6366c366c6cd82db1b61b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c763361b36366c16b6368d9b1b3609b36366c366c6cd82d9b1ad86cd8d9b041762e4ecd17623a5a74b439c6d8d6c16cda6d09ad8d68d9b1b360b69b1b36366c11b3366c6cd82d6d8d684da6c6cd8d9b05acd9b1ad8208
  decide +kernel

theorem part_lrrrlrrrllllrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrllllrlrl part_lrrrlrrrllllrlrr

theorem part_lrrrlrrrllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrlrrrllllrll part_lrrrlrrrllllrlr

theorem part_lrrrlrrrllllrrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b636366c2d6c6d86c6b6366c1b3613956b2a3655b2a4b66c6cd86c6c6d3616cd8d8d726d09b2ad951b2ad69524
  decide +kernel

theorem part_lrrrlrrrllllrrlrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllllrrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b34d9b0d8d9a6cd0d9366c6cd86c6cd8d9b0d9b1b3606cda0b66c6c6c9b36366c366c1366ad46c96d3635a48d9b1b25b363649366c6cd86c6cd8d9b0d9b1b3606cd8d9b06d8ec3639b1b61b0d9b3605b36366c366c366cd86cd826cd8d9b0d9b1b360d9a6cd86cd366c0d9b1b0d9b1b361b1b36366c366c6cd81b366c0b66c6cd86b64d686cd8d9b0d69ad9046cd8d9b0d9b0d9b1b361b360b66c6cd86cd8d9b04d9b1b1b3685b3635a366c20
  decide +kernel

theorem part_lrrrlrrrllllrrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b638d939d1ad8db40b69b61b34d9b06d36686c9d8e366c6cd836c761b36366c0d9b1b04d99b25ad8d9b0da8d9236d1b1b25b363649366d8dcc1ce9b416cdb1d8399b3636c0d9b1b360db1aec781b36366c09ce8d6ce1b0d9b637302ec71b36366c1b3a3669b3606cd8d86ce6c6d8399b3639b0366c6cd811bc70dce0d9b1b0da6d86b635b02d9b1b361b361b36366c366c135b3c1b86cd85b3636366c20
  decide +kernel

theorem part_lrrrlrrrllllrrlrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrlrrrllllrrlrrl part_lrrrlrrrllllrrlrrr

theorem part_lrrrlrrrllllrrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrlrrrllllrrlrl part_lrrrlrrrllllrrlrr

theorem part_lrrrlrrrllllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l (by decide +kernel) part_lrrrlrrrllllrrll part_lrrrlrrrllllrrlr

theorem part_lrrrlrrrllllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b2d935b6360b5a66c9b3366c6c135d23671b25b3636493cc7616b66c6d0ed34274cba9d11b4db0db1b0dd1b636c0b6c6d86c74e8d86cd86cd8e66c366c13696cc5ad8d366c20b5a66c9b3366c6c16cd8d364da69b3609d4b5a91b36364b66c6c926b66c6b60eb6360b59b361ad9b04ed27585d98ecd08d9b1b361b361b36366c366c16cd98d9b0d9b1b3609b3636366c2d9b1b1b36104
  decide +kernel

theorem part_lrrrlrrrllllrrrrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x733b1d83a5d8e8366c6cd82d69b46cd8d9b04d9b1d8e8d86cd8d9b05b3635a366c6cd8235d26d1b36366c16cd366c6cd8274b635a366c6cd82da69b36366c10d9b1b361b36366b05b36366c366c6cd826cd8d9b0d69ac6b4d682d9b1b361acd8d66b411b36366c366b46cd60b66c6cd86cd8d9b04d9b1b361ad3968d66b05b36366c366b1b36082
  decide +kernel

theorem part_lrrrlrrrllllrrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366b1b360b66c6d86c6b63b0d9b1ad81b36366c1366c6cd86c6cd8d9b0d86b4d68d9b05b36366c6b61b0d9b1b3608d69ad86b4d9b074e86c9763b0ec63a67630d9b1b3609ad366c363a6364b66c6cd86cd8d9b04366c6c6d25b36366c366b46cd6826b4d68da35a4b59ad1b3586b4d68e5c9ad046cd366c36363692d9b1b1ad242
  decide +kernel

theorem part_lrrrlrrrllllrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrllllrrrrll part_lrrrlrrrllllrrrrlr

theorem part_lrrrlrrrllllrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d368dcc6d82d9b4da1399b3636c1ce366c6cd81b36366c3635a7361b05aec70d6d8f0366c7363c3608db1c6c973a36c6d82738d69ad8374364b6763b06ba61b3636c3635a7361b0437386c6c96d3730d6c6b609b34d9b0d8d8d92db1d86c7363b0d86cd8d9b046d8d8d92d9a6cd86c6c6c90b6c5e26d368d6c6cd82d9b636c11b39b42db1369b1ccd8ec71b05acd6c6b608738da6d82d9ce1366c73361b36366c16d8d6c366c6cd82369b61b635b05b8da6d827638d8db1d86cd8d9b0366c6cd82d6c73361b36366c104
  decide +kernel

theorem part_lrrrlrrrllllrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlrrrllllrrrrl part_lrrrlrrrllllrrrrr

theorem part_lrrrlrrrllllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrrllllrrrl part_lrrrlrrrllllrrrr

theorem part_lrrrlrrrllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrllllrrl part_lrrrlrrrllllrrr

theorem part_lrrrlrrrllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrlrrrllllrl part_lrrrlrrrllllrr

theorem part_lrrrlrrrllll : start.l.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlrrrlllll part_lrrrlrrrllllr

theorem part_lrrrlrrrlllrll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b4d68dc5c9ad0d69b1ad35a0b5a6c6b4d686cd8d69ad04d9b1b361b36366c16cd8d9b0d9b1b3608d69ad616d3689b8b91acda3669b360b5a6ccd9b04da6b45b36886d368b69b44db16e23666cd86cd8d9b05acd9a3669b3609b4d6a2da6b4417368b7135a35ad85d689cd8b710e717389cb46b5366cc2d69ad6139b45b8826b4d8e5a6c35a6c78b93582d66c6b4d86b4d8d69b04366c6b4d686cd8d69b06cd8d66c35b3606cd8d9b0d6a366c6cd86b416e2d93968db1ad616d36c27368b9b10d69ad1b4da2d9b139b1738835a6b46cda2e6c4f1721ad35a39c5ce26e2e40d69b1ad361acb969b06cd8d69b0d5b3208
  decide +kernel

theorem part_lrrrlrrrlllrlrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d68d9726b435a6c6b4d6835a6c6b4d686cd8d69ad0366c6b4d86cb5a6c1b3635a6c356c82dac6b45b4db09b4d8b66d11b3636364d9a6cd86cd8d9b02d5a6a6b66359b047339c2d9ce135a696d3486d368b9b139c5ce235a6cd86cd366c16cd9b0d9b3609ad35b30b5a6b510e717389b8b646b668d6cd82d6b1ad684da6d16d36881b2e4d6366d85b2365a9b2d0d69b1b62dc4d686cd2db1e1b104
  decide +kernel

theorem part_lrrrlrrrlllrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c135ac6b36685ad35b308d9b1b361b36366c16cd8d9b0d9b1b3609b34d9b0d9b1b360b666cd86cd8d9b04366c6cd86cd8d9b05b34d9b0d9a6cd826b66359b342d6a6b6611b36366c366c6c2d9b1b361b36366c1366c6cd86cd8d85b34d9b0d9b1b36082d99b346cd8d9b05ab66359b3609b4d68b66d11b36366c366c6cd82d9b1b361b36366c1356cc6ccd9b05ad6359b3086cd9b0d9b360b5b346b6684da6b516d3688d9b1b361b36366c16cd8d9b0d9b1b3609acd98d9a6cd82d6cc6ccd9a104e6c5b89ad1ad35a8b69ad139721cda2e6c4d68d69ad16d35a89cb905cb4d8e6d173626b43c5c9ac6cda2e6d135a08
  decide +kernel

theorem part_lrrrlrrrlllrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ce2d93968d6b1ad616d36c26cda2e6d10d69ad1b4da2d9b44e6c5ce20b5a6b46d368b9b1371721ad35a39c5ce26e2e4135a6c6b4d86b4d8e5a6c16cd8d69b0d9b1ad3608
  decide +kernel

theorem part_lrrrlrrrlllrlrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlrrrlllrlrrl part_lrrrlrrrlllrlrrr

theorem part_lrrrlrrrlllrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrlllrlrl part_lrrrlrrrlllrlrr

theorem part_lrrrlrrrlllrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrlrrrlllrll part_lrrrlrrrlllrlr

theorem part_lrrrlrrrlllrrll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad35a35a6b435a6b46b4d68359ac6b4d686b4d635a6b40d69b1ad35a1acd8d69ad06cd8d69ad0d9b1ad35a02d69cda2f11e2d366d8db05b9d086e2e4e6d16e2366d3685d89b4db0d9a6cd82db46cd6c106b4d68d69d8b435a72d1cb4e6da16e207368b7139c5ce2369ae61b34d9b05b36c366cd826b66c366cd82d6b46b5a10e717389b8b91ad9b0d6cd82d6b1ad684db1b585b4da20e5a6cb46cd6d0b9b44da6d85d368872d35a369b45cda26cd8b9c404
  decide +kernel

theorem part_lrrrlrrrlllrrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1acd68d66b435a6b46b4e5a0b66b1b3586b35a35a6b4135a6b472d371721ad35a3c5a6e2e416b4d68d69ad0d69ad1ad35a08d69ad1ad39686b4ec5e23969ce6d0bb105b35a359ad0d69ad1ad396826e70bb1366d1b366c16e35b42366d3685b709b4d8d9b1b360b59ad8d6c10db46cd6c1735b426b58d6b42db1b611b636c366c6cd82e746b635b04d9b1b361b36366c16cd8d9b0d9b1b36082d69ce8bc478b4ed36179886e2e4e6d16e2366d3685b626d36c35a6cd82d6d1b35b0410
  decide +kernel

theorem part_lrrrlrrrlllrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lrrrlrrrlllrrll part_lrrrlrrrlllrrlr

theorem part_lrrrlrrrlllrrrlll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrrrllrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b34e66c6c366c6cd82d673361acd9b04d9b361b3616b668d6cd08d9a6cd86c6cd36686c96cd8d9b0d8d9b1b361b0d9b1b3609b3636364b66c6cd86cd8d9b0435a69b636c16cd369b426cd8d8d92d9b1b1b2435b346b66c16d8d6b09b636c2da6d11ce39c36366c6cd86c366c6cd82d9b1b63b0d86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36086d36c2da6d1366d17388d9b1b361b36366c16cd366c366c6cd826b366c3669b360b66cd86cd9b040
  decide +kernel

theorem part_lrrrlrrrlllrrrllrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d8db0e66c6cd82e71ad8d6c1399b1b63b0d9b1cd81b36366c16cd8e6738dc0d9b1b3608db1b1b25b4da35b1b3609b4ec3669b360da6cd0d92f19b36366c1d8e366c6cd81b36366c10d6c6d1b26d3730d9a6cd816b4d8d4d9b361b366c09ada760dc364b66c6c6c90e6d3685d89b36c35a6cd82db46cd6c11b36c6d82dcda135d8f06b6c7606cd8d9b05b4dcc366c6cd821b36c359b360b71adb04d6cd1ad9b05b635ac2376386bb1c1b36366c16d368d6c6b609b36366c7361b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrlllrrrllr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrlllrrrllrl part_lrrrlrrrlllrrrllrr

theorem part_lrrrlrrrlllrrrll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlllrrrlll part_lrrrlrrrlllrrrllr

theorem part_lrrrlrrrlllrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1e2d365a371ad6c1736c26d36c2da6d10d969ad1b4da2e9b44d9b1738835a6b478b93717886b4d68dc5c9ce2d9035a6b46cda2e7139c5ce21ad35a39c5b89b2d06b4d68e716c9cb435a6b472d35a02
  decide +kernel

theorem part_lrrrlrrrlllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l (by decide +kernel) part_lrrrlrrrlllrrrll part_lrrrlrrrlllrrrlr

theorem part_lrrrlrrrlllrrrrlll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d36c366c6cd82e71b635b04d9b1b63c361b36366c16b6366c366c6cd82378c6bb1c1b36366c16d368d6c6cd826cd8db0d8d6c761b0d9b1b360b66c763361b36366c10d9b1b361b36366c16b635b0d9b1b3609b34d9b0d9b1b360b59b361acd9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlllrrrrllr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7638d9b1b360ec71b36366c0d9b1b360b5b1ae6c7606cd8d9b04d9b1b361b1b36366c361b36366c16cd8d9b1b361b0d9b1b3608e6c761b36366c1b3636c366c6cd81b36366c173366c7360ec71b36366c0d9b1b3609b36366c36366c6cd86cd8d9b0366c6cd682d9b1b361b1b36366c361b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c6cd86c366c6d0b66c6cd86cd8d9ac1366c6cd86cd8da16cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlllrrrrll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlllrrrrlll part_lrrrlrrrlllrrrrllr

theorem part_lrrrlrrrlllrrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6e70bb1369b46b6399b05b8db1b608d9b4db05b709b98d76383b1c6c6d8f0d9b1b3602da6d1ad8d9b0439b46d8d6c16cda6d09ccd8f19b36366c0d9b1b360b5b1ad86cd8d9b046d8dcc35b1ad82e746d8db04db1d86cd8d9b06d8ec366c6cd81b36366c16cd8e66c366c6cd820b5a6e742ec478b4d9b4db05b9c21b62f1369b46b6366c16cdb1b608d9cda16d89b6378c366c6cd82e6d1ad8d6c104
  decide +kernel

theorem part_lrrrlrrrlllrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrlllrrrrll part_lrrrlrrrlllrrrrlr

theorem part_lrrrlrrrlllrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cb4e6d85b88ec5c9b36c6f182e74da10db61789d368b711b36c6d82dce1369af1c1b36366c16cda359b36082d69cb46b4ec5c86b4e5a3c5a6cd6d0b6d104da6d17362738b9c46b4d6e38366c6cd82d9b61acd9b04d9b361b366c16b668d6cd08738b9c4e716c8d9b361b366c16b668d6cd09ad635ac2da6d84172d365a371ada1736c26d8db0b69b44365a6b46d36c2e9b44d9b45ce208
  decide +kernel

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

theorem part_lrrrlrrrllrlll : start.l.r.r.r.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad9a2eb13ad17523a5a68d9b1ad1d9a2ec4ed3617588e969d62e905ad3635a74b46b35826cd8d68d6b45d689cb91d62e93b45c82d69b1d2d358d66c11acd35a74b46b3582d66cd8d684d9a74b4e96359a16ad9a6c20
  decide +kernel

theorem part_lrrrlrrrllrllrll : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x74b4e968d9a356c96b5b1b09b2d92d6cd8d846b42d66c6b1da68bac4eb4d85d988e969d4b413a5a74b1ac6cb64b56ccd84d96c96ad9b08e97485ad34d6b636176689ad9a6c2ecd11d4ba4ea5d208
  decide +kernel

theorem part_lrrrlrrrllrllrlr : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d69b0bb3135ad8da176688eb1749d98ba4366c6cd86cd8d9b05ad8d68d9b1b3609b36366c366c6cd82d9b1ad1b36366c11ad8da366c6c2d9a6cd8d9b04d9b1b46cd8d85b4d366c6cd820ba5a74b46b4d61b34d9b1b360b5b3635b04da69b36366c16b366c6cd8235b3635a175a6c26b366c6b60bad36104d6cd8da1769a26b5a8bad11d9a2ea4eb45d486cd8d9b0d9b1b360b669ad86cd8d9b04d6a6b6616b4d6a2366c6b46cd8d85ad36366c6cd826ccd63669b0b569b3366c105d62e93c5c8d66c359b1b34d9b05acd99b3426d35a2db446b366c6cd82d6b63684d66ad985ad6a208
  decide +kernel

theorem part_lrrrlrrrllrllrl : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrlrrrllrllrll part_lrrrlrrrllrllrlr

theorem part_lrrrlrrrllrllrr : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b34d69ad1acd82d66cd3584d66b4d635a16ad69a235acd17589d68ba90
  decide +kernel

theorem part_lrrrlrrrllrllr : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrlrrrllrllrl part_lrrrlrrrllrllrr

theorem part_lrrrlrrrllrll : start.l.r.r.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrlrrrllrlll part_lrrrlrrrllrllr

theorem part_lrrrlrrrllrlrl : start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b5a68bac4d6b345d623a969d2d0d9b1b361ad3a5a35a6b416b4d8d69ad1acd609b36366c3b169d62e91ad3a5a0b5a6c6b4d68d66b046b4d8d69ad1acd60b59b3635a135a69ad35a359ac16b366c6b420
  decide +kernel

theorem part_lrrrlrrrllrlrr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4d35a6b46b3582d66cd8d684d669ad35a359ac16b366c6b42356cd36176689ad69b0bb310e969d98ba46b4e9686e369b42e6c4d76386ba46cd8d9b05b4d35b1b3608d9b63685e6c26cd366c6b60b5ad8da105ad35a35a6b43c5a6b69b42f311d8b4ecd17482769a2eb13b4d85d623a5a758b43b1d1b1ad1b36366c16b4d8d9b1b3609b3635b0d9b1b360b5a6d1b36366c11ad36366c6cd82d66cd8d684d69b1b3636616ccd9b1b36082d69ad1ad35a1acd9b1ad82eb4d84d66cd8d9b05ad6c6b423b4d85d626b5b1b42ecd1046b4d68d66b0e9749d4bac46b42d9ac6b46b4e968d69ad04d69ad1acd61ad92ecc4d5b25ad69a235a16b358d68eb169d98ba46b4d6820
  decide +kernel

theorem part_lrrrlrrrllrlr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrlrrrllrlrl part_lrrrlrrrllrlrr

theorem part_lrrrlrrrllrl : start.l.r.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrllrll part_lrrrlrrrllrlr

theorem part_lrrrlrrrllrrll : start.l.r.r.r.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b3635a35a6b46cd82d69b1b36366c13669ac6cd8d9b05acd366c6cd08d9a6cd8d685acd69b09acd9a6b42d6b3443969ad1d2d35a1cb4d68d9b45cda272d05ad36359ac35a6b1cb4d6826cd8d9b0d9b1acd82d9b1b361b36366c11ad3968d66b0d66ccd685ad6c27368b6c475a6c2ecd135ab6175a20b66c6cd8758ba4f1723a5a762e4135a6c6b361ad3636c5e26b416cd8d9b0d69b1cb4d820
  decide +kernel
