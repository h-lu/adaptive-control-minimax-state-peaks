module

public import PeakReview.Proofs.MixM1.Part0040

/-! Mixed root 1, leaves 804765 through 824127 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllrrrrr : start.l.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x771d8ec1b3a740bce3b1d83674e813b36366c1766c6cd823b63b05db1d827664bb363910ec66cda35b1ad8366cda07638da6d1ad8d6cd8ec06e36c6d80738db1b60d9b4da0d9b1b361b36366c1ad8d6c366c6cd80e9b46b635b06cda6d06cd8d9ac366c6b4d6835b1b361b36366c016b9b87835b39c36c0db1d86cdb0d69b360db1b35b01b70ec36c6d86cd8d9b06d368d6c6b6008
  decide +kernel

theorem part_lrrrlllrrrr : start.l.r.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlllrrrrl part_lrrrlllrrrrr

theorem part_lrrrlllrrr : start.l.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lrrrlllrrrl part_lrrrlllrrrr

theorem part_lrrrlllrr : start.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlllrrl part_lrrrlllrrr

theorem part_lrrrlllr : start.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlllrl part_lrrrlllrr

theorem part_lrrrlll : start.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l (by decide +kernel) part_lrrrllll part_lrrrlllr

theorem part_lrrrllrlll : start.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b34d98d69ac6b360d9a6cc6b36366c0d5b3351ab568359a6cd3661acd3669b30753a83a5a74b46b4d686b366c6b435ad360d9a6cd8d6c1acd69b40b5b4d87586b5a6c3b3411b4b5a6b43ac746b668eb05d2e988762e93a5a35a68da6c6cd8d9b06b35ad06b34d96c8d69ab416cd69b0d6cd0d5ab61d608d696cc6b69b0d6c356b1d82eb1d1d8e841ad35a359b0e9d1d63a16b4d68359b1b361ad2d90d99a758e8ea62d69a1ab4d696c80
  decide +kernel

theorem part_lrrrllrllrll : start.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x752e93a9748d5a35a5ad26ccd69b416b4b5a4d66b4d68274ba435a6b46b4d61ad9b1b42ecd1359b34d85ad9a23a9749d4ba40e969a9a9b2d69359ad4d682d56b49ab56a6a135a1ad335356b4d85ad9a26b59a2eb44752e93a580
  decide +kernel

theorem part_lrrrllrllrlrll : start.l.r.r.r.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad69b0bb3135acd17588ea5d274b0d9ac6cd87668bb13ad36176623b169d98ba41b3635a35a74b46b3581acd8d9a35ad1d6878e17668bac4eb45d883669ac74cd8b5c905ad363a5a74b46b35a0d9a6b358d68359a758ba4ec5d235a6b06b3696b408
  decide +kernel

theorem part_lrrrllrllrlrlrll : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74b4eb1748d69ad0d69a6ccd85acd9b1ad09ad34d9b0b666cd8d9b0474ea2d6a76610b59ac6b475a6c2ecc4d6cd8da1769b08eb169d98ba413b31749d98ba46b4d46b636366c2d9a6cd8d9b04d9b1b1b16cd36235b276616b4ec216b34d635b17626ad8b5b11d8bb13b176208
  decide +kernel

theorem part_lrrrllrllrlrlrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x75b1b42ecd135b3635a1769b08ecc5d2769a2eb10d9b1b361b36366c16cd8d68d9b1b3609b36366c366c6cd82d9b1ad86cd8d9b046cd8da366c6cd82da69b36366c1366c6b46cd8d9b05ad36366c6cd820e969d62e91ad35a1b34d9b1b360b66cd8d6c135a6c6cd8d9b05b3366c6cd8235b3635b05d69b09acd9b1b360b5b3635a10366cd8d6c16b5b1b09acd5ac2d6b4475a6c2ecc4eb36175a21b36366c366c6cd82d9b1b361b36366c135a9ab6616b4d6cc2366c6b61b36366c16b6368d9b1b3609b33668d9b1b360b666b1b66c107662e93ad1788e969d2c359b1b34d9b06b3666cd06d35a366c16ccd9b1b360b66cd8d6c135a6d9a16b36202
  decide +kernel

theorem part_lrrrllrllrlrlrl : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrllrllrlrlrll part_lrrrllrllrlrlrlr

theorem part_lrrrllrllrlrlrr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4d35a74b46b3582d66cd8d684d669d2d3a9748d6685acd9a6b08d6b4d85d9a2759a2eb10
  decide +kernel

theorem part_lrrrllrllrlrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllrllrlrlrl part_lrrrllrllrlrlrr

theorem part_lrrrllrllrlrl : start.l.r.r.r.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrllrllrlrll part_lrrrllrllrlrlr

theorem part_lrrrllrllrlrrl : start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b5a6c2eb135ad36176623ac5d2758ba4366c6b61ad35a35a6b41ad36359ad1b3581b36366c3a5a758ba46b4e96835b1b46b4d68d66b016b4d8d66b46cd8359b3635a0d69b1ad35a359ac1b3366c6b408
  decide +kernel

theorem part_lrrrllrllrlrrr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d8d69ad1b3582d66cd8d684d69b1ad35a359ac16ccd9b1ad08d6cd8d85d9a26ad69b0bb3443969d62d1ad35a1b39d0b6c4d6c6d1b36366c16cd35b1ad8235b63685e626cd366c6cd82d6b4da106b4d68d66b43969da6d0bb11d2d3ac5d20769a2ec4eb4d85d988e969d62e90d9b1ad1b36366c16d36366c6cd826cd8d6c366c6cd82d6c6d1b36366c11b4d8d9b1b360b59b3635b04d6c6d1b36366c16cd366c6cd820d69ad1ad35a1ad9b1ad82ed361359b36366c16b5b1ad08ed3617589ad6c6d0bb4d1016b4d68d66b0ea5d26b5a62ecc46ad42d9b1ad1ad3a5a35a6b4135a74b46b3586ad9b1a2d6d3613666cd8d85ad6c6d08d96e885acd635a3ac5a7668ba46b4e96820
  decide +kernel

theorem part_lrrrllrllrlrr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllrllrlrrl part_lrrrllrllrlrrr

theorem part_lrrrllrllrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrllrllrlrl part_lrrrllrllrlrr

theorem part_lrrrllrllrl : start.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrllrllrll part_lrrrllrllrlr

theorem part_lrrrllrllrr : start.l.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad358d9a3ac5a74b46b4d68366c6cd1ad35a35a6b03569d2d3535986b35a66a0d99a6b4d636686b34d9b1b307568ea0
  decide +kernel

theorem part_lrrrllrllr : start.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrllrllrl part_lrrrllrllrr

theorem part_lrrrllrll : start.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrllrlll part_lrrrllrllr

theorem part_lrrrllrlrl : start.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b358d9b0d66b46b35a0d9b1b361b35a366c0d66c6cd86b4d68d69ad06cd8d9b0d69ad1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d98d9b1b360d9b1b346cd8d9b00d9ad1acd6874ba46b66b435c86b4d68d69ad0e66b9b43b05ccecc742365ad35a1b98b6906cd68d9ac396cd68366b46cd86b435a6b46b4d61ae98b5a6b41ad35a366c365c80
  decide +kernel

theorem part_lrrrllrlrrl : start.l.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad3968d69cb435b6385cb4db1720d69ad1ad35a1b62db10d9d3685dc26d34d9ac6cd82d9ad8da11d98ba4d6b4d85d9886d368d6c6b5839c6d36c0d66b46b4d686b4d68d69cb41b35a366b0d66b46b35a02db1b46b58da174d36c6d826b35a366c35a6b46b42d6c6d1ad35a359ad041cb4ecc5d88d69d2d0e6e1b61b6368d9ac6cd68369b1b635b016b9d0ec3666cd635b06b5b1b40835a6b46b46cb9e135a1ad35a35a6b435a72d1ad35a074b4e968d6a35b26b5b1b05b4b6935b363609ad0d69ad1ad35a1d98ba4d6b4d85d988d69d2d00
  decide +kernel

theorem part_lrrrllrlrrr : start.l.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a35a6b435a6b46b4d6835a6b46cd86b4d68d69ad035a6b46b4d686b4e968d69ad06b4d68d9b0d69ad1ad35a0366c6cd86b4d68d66b06cd8d9b0d69ad1b3606cd8d9a35a6b46b358366c6cc6b4d68d9b00
  decide +kernel

theorem part_lrrrllrlrr : start.l.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllrlrrl part_lrrrllrlrrr

theorem part_lrrrllrlr : start.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrllrlrl part_lrrrllrlrr

theorem part_lrrrllrl : start.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l (by decide +kernel) part_lrrrllrll part_lrrrllrlr

theorem part_lrrrllrrllll : start.l.r.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b9b0ec359ad8da1ada6c0bac746b668eb04d9b46d8db06cda6d06cd8d9b0d9b1b35835b1ad1b36366c05b4d8d6c6b60e66d36835b1ad1b358d9b06d36366c6cd808e6758e85ae926d8db0da6c6b635b07336d02d6e1d86b35b1b435b4d810d9a6cd8d686b35a6c1b34d9b1ad0d66c16b668eb0d6cd1d826cd8d9b0d5ad360d9b1b361ad4366c6cd86b51b35a0b66c6b46b35a366b06b4d8d5a1b363668d5a8d6b1ab5046b668ec35b1d82e99d3135b1b46b46d363686d68d8d9b05b34d6b4359b0da6b46cd820
  decide +kernel

theorem part_lrrrllrrlllr : start.l.r.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x73366b61cd8399b369b435ce0366e1b61b368da6b60d6c6cda06ce70db0db1ad86cd8d9b06d368d6c6b600b5b8f06bb1d81e38d9ad86cd83b1c738da6d0d9b3601366d1b35a1ad8d9b41ad35ac35a6b581b4d8d9b1b360d99ad35a0d69b336686b4d66b01ad366c35a6cd8366b46c359b31b1b360d9b1b361b36366c1b36366c366c6cd81b34d9b0db360d9a6cd1b016d36c366d0d69ad1b360d9b4d86b6686b4d68d9ad035b1b1b361b1ad366c36cd8369ad1b0db346c6cd808
  decide +kernel

theorem part_lrrrllrrlll : start.l.r.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l (by decide +kernel) part_lrrrllrrllll part_lrrrllrrlllr

theorem part_lrrrllrrllr : start.l.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b4d68d69ad0e66b9c3b05cb4eb174835a6b46b4d686b98b5a435a69acc6b35a6c35b34359acd61ada0bac5d89d68ba906b33663ac74763a174b4835a6b1acd86b4d68d69ad06b36366c365ad35a06ccd4e969d29ad343569ad2d980
  decide +kernel

theorem part_lrrrllrrll : start.l.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l (by decide +kernel) part_lrrrllrrlll part_lrrrllrrllr

theorem part_lrrrllrrlrllll : start.l.r.r.r.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d68d69ad1b3582d69b1b36366c1366c6b46cd8d9b05ad36366c6cd823669b36366c16b35b1ad09b34d9b1b342d66cd358435a6b474b4d686b4d68e6d16e26b41ad36359ac35972d35a06cd8d9b0d5a8d9b1b361ab505ad3a5a359ac366b35a175b09cda2db11d69b0bb3135ad6175a20d9b1b361d8ce70ba5a762e9035a6c6b4d86ccb71e1b11b36366c3596cd208
  decide +kernel

theorem part_lrrrllrrlrlllrll : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b34d9b1b360b66cd8d6c1359b1b34d9b05acd99b34235b3635b05d69b09acd9b1b360b5ad8da10d9b1b361b36366c16cd8d9b0d9b1b3609b33668d9a6cd82d5b31b3366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820ed36176626b5b0bad11d62e93b345d886cd35b0d9b1b360b59b46cd8d9b04d69ad985ad35ac235a6c6cd8d9b05b3366c6cd826ccd68d9b1b360b66c6cd366c10369ad173689ad1ad3666cd0b59ad6136d16e21b368e6d0e62d6cc6ccd9a16b5359b309cda2db106e2f135a3ad17589cb4371e1b16d35a366d0e7082
  decide +kernel

theorem part_lrrrllrrlrlllrlr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6d35a8b69b44dc5c8d66c6cd366c16b3666cd09b4d68b66d10da6d16cda26d8b711b33668d9b1b360b56cc6b4d9b04da6b45b4d68839b45b89ad1ad6c2eb44db16e21ce2e713968d69ad985ad35ac27362dc40d69b1cb9361b32e6691acd8d69b0d56cc82
  decide +kernel

theorem part_lrrrllrrlrlllrl : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_lrrrllrrlrlllrll part_lrrrllrrlrlllrlr

theorem part_lrrrllrrlrlllrr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6b4e968d66b0d66b35a16b5b09cda2db11d69b0bb344d6b585d6882d9b1b361d62e93c5c8e969d8b904d69b1acd86b4d8db1789ad05b36366c35a6c72d3608d9b1b361d9a2ec4eb4d85d988e969d62e905b3635a35a74b46b35826cd8d9a35ad175a278b91d98ba4eb45d882d9a6b1d8b4d6359ac10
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
  apply Work.checked _ 0x1ad35a35a72d0d69d8b91ad373a17620d9ad1acd686b4d68d69ad036e17626b68d9ad82d9ada11b369b42db1369a6cd8d9b05b35b1ad821b8d6b60b9b684db1ad616d36c2369b61b36366c16e36c6b609b36366c366c6cd82d6c6cd86cd8d9b041ad371723969da6c2ec43c5c9cd8b711ce6d0bb1366d86b4d9b05b8d9ad8202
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

theorem part_lrrrllrrlrlrl : start.l.r.r.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d69b0d9b1ad360d9b1b361b36366c0d9b1b361b36366c1b36366c36cd80b969ad1d2d35a1ad35a39b45cd89ad05ad36359ac35a6c72d35a09b36366c366c6b360b66c6cd86cd8d9b04366c6cd86b66c1b36366c35a1b36366c35a36cd86b416b4d6365c9ad0d69b1ad35a0d66c6b4d686ad69ad0366c6cd86ad46cd8d9b0d6a08d9b1b361b36366c1b36366c366c6cd81b36366c36cd8366c6cd86c16cd8d9b0d9b1ad360d9b1b361b36366c0d9b1b361b36366c1b36366c35b36026cd8d9b0da366c6cd86d0db361b1b360b66c6b4d86b5a6c1b36366c35a86cd8d9b0d68db361b410
  decide +kernel

theorem part_lrrrllrrlrlrr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad8d6c366c6cd60da6d86b635b0366c6b35a1b3635a6b41b36366c366c6cd80b66c6cd86cd68d66b416b635b0d9b1b3609ad35a35a6b435a6b472d39b45e20b66b46cd61ad35a35a6b410d9b1b361b36359ac1b36366c366c6cd81b36359b0d9b1b360d9b1b361b36366c05b35a359ad0d69ad1ad35a0d9b1b3586b35a359ad035a6b472d371721ad35a3969b2d06b35a35a6b435a6b46b4d6808e71b4da1b366c1ad8d9b0d9b1b360db1b61b36366c05b4da36c6b60d9b4da0d9b1b361b36366b41ad8d68d9b1b36026d8db0d9b1b360da6d1ad8d6c0d9b1b361b36366c1b36366c366c6cd80b5b1ad86cd8d9b06d368d6c6b606cd8d9ac366c6b4d68366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrllrrlrlr : start.l.r.r.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r (by decide +kernel) part_lrrrllrrlrlrl part_lrrrllrrlrlrr

theorem part_lrrrllrrlrl : start.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_lrrrllrrlrll part_lrrrllrrlrlr

theorem part_lrrrllrrlrrl : start.l.r.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d2d3a5a35a6b43669b3635a16b5a6c26cd366c6b42d66b4d846b5a6c2eb135ad361758835a6b46b4d61d62e93b345d623a5a74b40e969a9acc6cd366c6b42d66b4d84d69b3635a16ad69b08d6b4d17589d9a2eb106b33535b345d627668bac474b4e940
  decide +kernel

theorem part_lrrrllrrlrrr : start.l.r.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd9b0bb1359ad3685ad9a23ac5d27668bb10da6d1ad8d6c16e369b426cd8d9b0d9b1b35a0b5b1ad1b36366c11b4da35b1b360b669b4db04d9b1ad1acd6366c16d36366c6cd820e5a758ba46b4d686cd8b6c4da6c6b635b05ccda6d08d9cd85d89acd69ad0b5b3440d66cd8d685ada6c26b3669ac2d6b3447668bac4eb45d486cd8d9b0d9b1ad360b66c6b61b36366c1366c6cd86cd8d9b05b363668d9b1b3608d9b1ad1ad35a366b05ad36366c6cd826cd35a366c6cd82d669b36366c10758ba4eb1748e969a35a6c6cd8d9b05b34d9b1ad09ad358d9b1b360b669b34d9a11b3366c6b42d9ad36135a6cd35a16ad66880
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
  apply Work.checked _ 0x1b99c8ab69b46d26b5a4d68d6a454ad9c6d86d8d85b3635a6d86c366c6c26cab6546cab6549b36366c366b46c2da6c6cd86b9d84da13655b2a36956b4a9156d36366c3569ad0b66c6c6cd84d956ca8d95b294d9b1b1b3616b34d689b2ad546ab528a94
  decide +kernel

theorem part_lrrrlrlrll : start.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1acd6366c366c6c6cd8366b46cd366c1b36366c366cd80d9b1b1b26cd8d9b0d9b06cd8d9366c6cd80db1a6cd86ce46d39a0d4d9b1b1b1b3361ce936c46cd8d366c6b435b1a6b4d681b8e5c8d9b61a39b26d341359ad1b26cd8d9156cd8d4d69a8a8
  decide +kernel

theorem part_lrrrlrlrlrlll : start.l.r.r.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8b669354d9b16ce36709b2d90d65a9aa6cb664da5b20b66c6d1b34d85b2b549ad29b32d64d944
  decide +kernel
