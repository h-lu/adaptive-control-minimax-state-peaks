module

public import PeakReview.Proofs.MixM5.Part0010

/-! Mixed root 5, leaves 238981 through 260688 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrllllrlrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad36c5e23969e9b0bb10f169b8db1ad82d9b4da11b62f1369b46b6366c16e36c6d820b5a6b46b4d686b4ec5c8d69b9d0bb104d9ad8d6c1769b426ccd9b1b360b5ad8d68475a6d0bb3135ad8d685da6886b6366c366c6cd82db1b61b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c763361b36366c16b6368d9b1b3609b36366c366c6cd82d9b1ad86cd8d9b041762e4ecd17623a5a74b439c6d8d6c16cda6d09ad8d68d9b1b360b69b1b36366c11b3366c6cd82d6d8d684da6c6cd8d9b05acd9b1ad8208
  decide +kernel

theorem part_lrrrlrrrllllrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrllllrlrl part_lrrrlrrrllllrlrr

theorem part_lrrrlrrrllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrlrrrllllrll part_lrrrlrrrllllrlr

theorem part_lrrrlrrrllllrrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d8d8d9b0b5b1b61b1ad8d9b06cd84e55aca8d956ca92d9b1b361b1b1b4d85b363635d26d09b2ad951b2ad69524
  decide +kernel

theorem part_lrrrlrrrllllrrlrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllllrrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b34d9b0d8d9a6cd0d9366c6cd86c6cd8d9b0d9b1b3606cda0b66b46d1b49b36366b436a6b41366ad46c96d3635a48d9b1b25b4da36924d9b1b361b1b36366c366c6cd81b36366c1b63b0d8e6c6d86c366cd816cd8d9b0da6b64366cd86d36826cd8d9b0d9b1b360d9a6cd86cd366c0d9b1b0d9b1b361b1b36366c366c6cd81b366c0b66b46cd86b9c4d7486cd8d9b0d7326bcc761046cd8d9b0d9b0d9b1b361b360b66d1b4da1b368da6d04d9b1b1b4da16b4d68d7235a6b420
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
  apply Work.checked _ 0x733b1d83a5d8e8366c6cd82d69b46cd8d9b04d9b1d8e8d86cd8d9b05b3635a366c6cd8235d26d1b36366c16cd366c6cd8274b635a366c6cd82da69b36366c10d9b1b361b36366b05b36366c366c6cd826cd8d9b0d69ad1ad3b1720b66c6cd86b35a359ad046cd8d9b0d9ad1b3582d9b1b361b36366c1366c6cd86b4e968d66b05b36366c366b1b36082
  decide +kernel

theorem part_lrrrlrrrllllrrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366b1b360b66c6d86c6b63b0d9b1ad81b36366c1366c6cd86c6cd8d9b0d86b4d68d9b05b36366c6b61b0d9b1b3608d69ad86b4d9b074e86c9763b0ec63a67630d9b1b3609ad366c363a6364b66c6cd86cd8d9b04366c6c6d25b36366c366b46cd6826b4e5c8da396c92d66b46cd61cb4dc5c8e5c9d2ecd1046cd366c36363692d9b1b1ad242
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

theorem part_lrrrlrrrlllrlllll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrllllrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad3668d9b1b360b66b1ad8d9b04d69b34d9a16b4d66b08d9a6cd1b36366c16b358d9b1b3609ad3669b342d69acd610d6c6cd86cd8d9b06d35b0d6c6cd81b36366c366c6cd835a6cd1b66c05b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b34d9a366c6cd820da6cd685b36c26d68bad11ad3669b342d69acd6136b45d6886d8d9ad8369ad835a6d9b06b4d82d69b346cd8d9b06cd6366c6cd81ab5366c6cd835a6c10
  decide +kernel

theorem part_lrrrlrrrlllrllllrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ada369b360b6c6cd684da6b61ad8d9b05ada369ad82366c6cd86cd8d9b05ad8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9ad86b6366c16b68da6b609ad366c366c6cd82d9ad86b6366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820e6d16e274d6d0b9b446cd6c35a6cd82db1b35b04da6cd1b36366c16b4da6cd821cdb0b7136c6cda1736c2369ad86b6366c16b68da6cd826b6366c366c6cd82da6b61ad8d9b040
  decide +kernel

theorem part_lrrrlrrrlllrllllr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l.r (by decide +kernel) part_lrrrlrrrlllrllllrl part_lrrrlrrrlllrllllrr

theorem part_lrrrlrrrlllrllll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l (by decide +kernel) part_lrrrlrrrlllrlllll part_lrrrlrrrlllrllllr

theorem part_lrrrlrrrlllrlllr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad35a371727368b710d69cb47368b7139b617368835a6b46b4e5a1b62d69cb40e5a6e2e46d35b42e6d1369ad61735a21ce374782da6b6873686b6366b60da6da046b4d68dc5c9e2e4366c5b8e39b46e082
  decide +kernel

theorem part_lrrrlrrrlllrlll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l (by decide +kernel) part_lrrrlrrrlllrllll part_lrrrlrrrlllrlllr

theorem part_lrrrlrrrlllrllrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd68d6c6cd82d69b4d6c135a6cd36685b366b08d69b46cd8d9b05b34d9b1b3609ad366c6cd82d69acd684369b361b36366c16cd68da6cd826b6366c366c6cd82d9ad1ad8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd3668d9b1b36082e6d85ba26d68bb11ad69b42eb6139ad16da21b4d6d0b9b44d69b35a16d35b08d69b361b36366c16cd635b1b3609ad366c6cd82d69ad36684136b45b5a272d1b35a2dad13b1721ad366c6cd82d69b34d9a1366b45b5a2359ac6cd8d9b05ad3669b3426b4d5a8b6b44172d363b1726b0d9ad16d689d8b91b359ac2dad13b17208
  decide +kernel

theorem part_lrrrlrrrlllrllrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b4e5a39b45b89cdb0b7443969cb4736c2dc4da6b685cdb082d69ad1ad39686b4d68e5a6e2e413c5c9ad1b5a2ec4e5a1b8b93745e235a6cd685b35b09b5a2eb4416b4d8d69b0d69ad1b8bc4e5a08
  decide +kernel

theorem part_lrrrlrrrlllrllr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrrlrrrlllrllrl part_lrrrlrrrlllrllrr

theorem part_lrrrlrrrlllrll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrlrrrlllrlll part_lrrrlrrrlllrllr

theorem part_lrrrlrrrlllrlrlll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrlrllrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b0b66c6cd86cd8d9b04d9b1b361b363616cd8d9b0d9b1b3608d9b1b1b26cd8d9b0d9b1b05b3636364d9b1b361b3608d9b1b1b26cd9b0d9b05b36364d9b1b3609b36364b66c6c90d9b1b361b36366c16cd8d9b0d9b1b3609b34d9a366c6cd82d99b31b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b34d9a366c6cd821b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d82d9b1b361b36361b36366c366c6cd81b36366c366c6c366c6cd86d9b010
  decide +kernel

theorem part_lrrrlrrrlllrlrllrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b0b66c6cd86cd8d9b04d9b1b361b363616cd8d9b0d9b1b3608d9b1b1b26cd8d9b0d9b1b35816cd8d8d9366c6cd86cd8d6a08d9b1b1b26cd8d9b0d9b1b05b3636364d9b1b361b3609b3636364b66c6c90d9b1b361b36366c16b6366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6d0b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrlllrlrllr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l.r (by decide +kernel) part_lrrrlrrrlllrlrllrl part_lrrrlrrrlllrlrllrr

theorem part_lrrrlrrrlllrlrll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l (by decide +kernel) part_lrrrlrrrlllrlrlll part_lrrrlrrrlllrlrllr

theorem part_lrrrlrrrlllrlrlrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrlrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4d6c35b1b360b5b46d366c135a6cd86cd8d9b05b35a35a6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b04369ad86cd8d9b06cda369b3606b6366c366c6cd8369b361b66c05b36366c366c6c2d9b1b361b36366c1366c6cd86cd8d85b36366c366c6cd820da6b685cda26d8d9ad0ba6b611b4d9b0d9b1b360b66b46b4d9b04d69b346cd8d9b05ad4d6c6cd821b4d6d0e6d835b46d9b06d360b69b361b36366c1b35b0d6c6cd81b36366c366c6cd835a6cd86c10
  decide +kernel

theorem part_lrrrlrrrlllrlrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6d8d9ad82e9ada1366d1b4d9b05b6366b42366c6cd86cd8d9b05b4d9b0d9b1b3609b36366c366c6cd82d6c6cd86cd8d9b0435b46d366c16d8d9ad09b4d6c35b1b360b5b46d366c11b36366c366c6c2d6c6cd86cd8d9b04d9b1b361b363616cd8d9b0d9b1b360837172736c2dc46b68da6b60b69ada1366b61ad8d9b05ada366b6087368b71369ada173688d9ad86b6366c16d8d9ad826d366c366c6cd82d9b46b4d9b040
  decide +kernel

theorem part_lrrrlrrrlllrlrlrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlrrrlllrlrlrrl part_lrrrlrrrlllrlrlrrr

theorem part_lrrrlrrrlllrlrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrlrrrlllrlrlrl part_lrrrlrrrlllrlrlrr

theorem part_lrrrlrrrlllrlrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlrrrlllrlrll part_lrrrlrrrlllrlrlr

theorem part_lrrrlrrrlllrlrrll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9a6cd1b36366c1356a6cd8d9b05ad3666cc2366c6cd86cd8d9b05b36366c366c6cd826ad6366c6cd82d69b34d9a10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9a6cd1b36366c11b36366c366c6c2d9b1b361b36366c1366c6cd86cd8d85b36366c366c6cd820b5a6cd8d9b05ad3669b3426cd68b6b446b358d9b1b360b5a6cd36684d69ab516d6886cd8d9b0d9b1b360b66c6cd86cd8d9b04d66b1b36366c16b4d9a6cd08d9b1b361b36366c16cd8d9b0d9b1b3609b3366366c6cd82d5a9b36366c104
  decide +kernel

theorem part_lrrrlrrrlllrlrrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86b4d63969ad05b36366c359b1acd826cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86cd8d9ac16cd8d9b0d9b1b3609b36366c366c6b360b66c6cd86cd8d9b046b4d68d69ad0d69ad1b2d90b66c6b4d61acd68d69ad04d9b1acd86b4d635685b36366c359b1acd820b66c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b5a6cd1b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b34d9b0d9b1b36086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36359ac16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c104
  decide +kernel

theorem part_lrrrlrrrlllrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlrrrlllrlrrll part_lrrrlrrrlllrlrrlr

theorem part_lrrrlrrrlllrlrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad3668d9b1b360b5a9ad366c135a6ccd985b356a23669b346cd8d9b05acd6366c6cd826b4d9a6cd0b5a6b358435b1b361b36366c16d366c35b1b3609b34d9a366c6cd82d66cc6cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd3668d9b1b36082da6cd685cda26d68bb11ad3669b342da6b3584dad175a21ada366b60b69ada135a6d36685ad366b08d9b1b361b36366c16b4d9a366c6cd826b4d9b1b360b5a6cd366104
  decide +kernel

theorem part_lrrrlrrrlllrlrrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b35a369b360b6c6cd684da6b61ad8d9b05ada369ad82366c6cd86cd8d9b05ad8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9ad86b6366c16b68d9ad826d366c366c6cd82d9ad1ad366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820b9b45b89d35b0b9b446cd6c35a6cd82d6d1b35b04da6cd1b36366c16b4da6cd821cdb0b7136c6b685cdb08da6cd86b6366c16b68da6cd826b6366c366c6cd82d9ad86b6366c104
  decide +kernel

theorem part_lrrrlrrrlllrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlrrrlllrlrrrl part_lrrrlrrrlllrlrrrr

theorem part_lrrrlrrrlllrlrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlrrrlllrlrrl part_lrrrlrrrlllrlrrr

theorem part_lrrrlrrrlllrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrlllrlrl part_lrrrlrrrlllrlrr

theorem part_lrrrlrrrlllrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrlrrrlllrll part_lrrrlrrrlllrlr

theorem part_lrrrlrrrlllrrll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad35a35a6b435a6b46b4d68359ac6b4d686b4d68d69ad035a6b46b4e5a1ad35a3969b8b906b35a35a6b435a6b46b4d680b5a7368bc478b4d9b636c16e7421b8b939b685b88d9b4da17626d36c366c6cd82db46d35b041ad35a35a762d0d69cb472d39b685b881d35b42dd136c6cd6c1736c2369af186cd8d9b05b36c35a6cd826b6371c6c366c6cd82da6cd86cd8d9b0436c6cd685cdb09ada369b360b69ada11ad8d9b0d9b1b360b69ad86b6366c1366c6cd86cd8d9b05ad8d9b0d9b1b36083969b8b91b35b42e6d135b46d35b05d35b421e2e4dd1788db1b35b05cdb09ada369b360b6c6cd68404
  decide +kernel

theorem part_lrrrlrrrlllrrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1acd68d66b435a6b46b4e5a0b66b1b3586b35a35a6b4135a6b472d371721ad35a3c5a6e2e416b4d68d69ad0d69ad1ad35a08d69ad1ad39686b4ec5e23969ce6d0bb105b35a359ad0d69ad1ad396826e70bb1366d1b4d9b05b8d6d08d9b4da16dc26d36366c6cd82d66b635b0436d1b4d6c1735b426cd6c35b1b360b6d1b35b046d8db0d9b1b360b9d1ad8d6c1366c6cd86cd8d9b05b36366c366c6cd820b5a73a2f11e2d3b4d85e621b8b939b616e2366d3685b626d36c35b1b360b5b46d35b0410
  decide +kernel

theorem part_lrrrlrrrlllrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lrrrlrrrlllrrll part_lrrrlrrrlllrrlr

theorem part_lrrrlrrrlllrrrlll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrrrllrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x736370d8d9b1b361b0d9b1b360b99b1cd8dc361b36366c1366c6cd86cd8d85b36366c366c6cd823669b361b1b34d9a1b25b36366c36366c6cd86c366c6cd826cd8d8d92d9b1b361b36366c10d9b1b1b26cd8d9b0d9b1b3605b3636364d9b1b361b363609b3636364b66c6c6c90d6c73361b36366c16cd6c35b1b3609b36366c366c6cd82da6cd86cd8d9b046cd8e6c36366c6cd86c366c6cd82d9b1b63b0d86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36086b6366c366c6cd82da6cd86cd8d9b04d9b1b361b36366c16b6366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrlllrrrllrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d8db0e66c6cd82e71ad8d6c13c71cd8dc1b63b0d9b1b3606cd8d9b05b398e6736370366c6cd8236c6c6c96d368d6c6cd826d3b0d9a6cd8369b34364bc66cd8d9b07638d9b1b3606cd8d9b0435b1b61b26d3738366c6cd816cd8d8d9366c6cd86cd8d9b026b69d8370d92d9b1b1b2439b4da17626d3730d6c6cd82db46d35b046cdb1b60b73684d763c1adb1d81b36366c16d3730d9b1b36086cdb0d6c6cd82dc6cdb04d69b361b36366c16cd6c35a6cd82376386bb1c1b36366c16d368d6c6b609b36366c7361b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrlllrrrllr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrlllrrrllrl part_lrrrlrrrlllrrrllrr

theorem part_lrrrlrrrlllrrrll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlllrrrlll part_lrrrlrrrlllrrrllr

theorem part_lrrrlrrrlllrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1e2d3745c8dc6d35b05cdb426b5a35a6cd82db1b35b043745c9cdb0b711ada369ad82e9ada1366b61ad8d85b68da6b60835a6b478b93745e21ad35a3745c9cdb0b71039b616e26d35b42e6d11b4d6c35b1b360b5b46d366c135b1b361b36366c16cd6c35b1b360874d6d0b6d136c6cd6c1735b4235a6cd86cd8d85b35b0d6c6cd826b6366c366c6c2da6cd86cd8d9b041cb4f168e6da16e89b6366b42e6d843969b8b91b4d6d0b9b6135b46d35b05d35b4202
  decide +kernel

theorem part_lrrrlrrrlllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l (by decide +kernel) part_lrrrlrrrlllrrrll part_lrrrlrrrlllrrrlr

theorem part_lrrrlrrrlllrrrrlll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d36c366c6cd82e71b635b04d9b1b63c361b36366c16b6366c366c6cd82378c6bb1c1b36366c16d368d6c6cd826cd8db0d8d6c761b0d9b1b360b66c763361b36366c10d9b1b361b36366c16b635b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9ac16cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlllrrrrllr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7638d9b1b360ec71b36366c0d9b1b360b5b1ae6c7606cd8d9b04d9b1b361b1b36366c361b36366c16cd8d9b1b361b0d9b1b3608e6c761b36366c1b3636c366c6cd81b36366c173366c7360ec71b36366c0d9b1b3609b36366c36366c6cd86cd8d9b0366b46cd682d9b1b361b1b36366c361b358d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b1b361b0d9ad1b42d9b1b361b36366b04d9ad1acd686b4d68d6c85b36366b4366b1ad35a082
  decide +kernel

theorem part_lrrrlrrrlllrrrrll : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlllrrrrlll part_lrrrlrrrlllrrrrllr

theorem part_lrrrlrrrlllrrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6e70bb1369b46b6399b05b8db1b608d9b4db05b709b98d76383b1c6c6d8f0d9b1b3602da6d1ad8d9b0439b46d8d6c16cda6d09ccd8f19b36366c0d9b1b360b5b1ad86cd8d9b046d8dcc35b1ad82e746d8db04db1d86cd8d9b06d8ec366c6cd81b36366c16cd8e66c366c6cd820b5a6e742ec478b4d9b4db05b9c21b62f1369b46b6366c16cdb1b608d9cda16d89b6378c366c6cd82e6d1ad8d6c104
  decide +kernel

theorem part_lrrrlrrrlllrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrlllrrrrll part_lrrrlrrrlllrrrrlr

theorem part_lrrrlrrrlllrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cb4e6d85b88ec5c9b36c6f182e74da10db61789d35b42dd11b36c6d82dce1369af1c1b36366c16cda35a6cd820b5a72d1ad3b1721ad3968f169b35b42db441369ada173689b68d9ad82e9b6846b635b8e0d9b1b360b66d86b6366c1366c6e38d86cd8d9b05ad366c366c6cd821b6366b60b9b6135b46d366c16d8d6d08d9b1b8e361b36366c16d366c366c6cd826cd8d9b0d9b1b360b5b1b361b36366c105cb4dc5c8dc6cda1736c26b68da6b60b69ada10dc5c9ce8b711b68d9ad82e9ada1366b46b4d9b05b6366b4208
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
