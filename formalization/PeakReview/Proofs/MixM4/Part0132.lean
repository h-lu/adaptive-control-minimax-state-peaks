module

public import PeakReview.Proofs.MixM4.Part0131

/-! Mixed root 4, leaves 2590218 through 2592836 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rrrrlrrrlll : start.r.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ad68da3569b2d1b0da9b1ab5a360b9b51b61cda36c18e9969b38b991b61ad32e993665b8d88db06b4d5a368d5a6ad91b416d4da35a732d1b60e71ab5a36830d96a6cba646c6b64d6c8d86b4d6a36369ad46c16ad5a3569b32d98356a6cd5a0da6c6cd8346acb5a6b44d99738d88db0d5ab26cb9991b60d5a9ab646c6b535a8e0ba745a9b8d8cd69d11b61ad35a2d69d139c6c66b4d68c36c1ab4e65a8da365a9b2d6991b060d9b1ab5361d9c178bc49ab5a3635a6b46c3666e360b66d4d8767046cda363698e94b6a6d8731b363984d69ad1b1ad31ad3345ab5a3635a6b51b0d5a9b1b4d68d820
  decide +kernel

theorem part_rrrrlrrrllr : start.r.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1eb9c1ce1ed0ec1e393c741e66c6c73366367303b361d875cd0ecd603b363c66c6c1dc6c6cd8d8e66c03b64763c3e31d81d9c3cb66c00ecb9c63725d670ed836c0765ce31dc3b0e3cd877073803ec74783c8f8ce5ce0dc6cd9839c6e46e39738076672da1ec01eccd1db1b61c6d6c307563d8e39c3b1d800
  decide +kernel

theorem part_rrrrlrrrll : start.r.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.r.r.r.r.l.r.r.r.l.l (by decide +kernel) part_rrrrlrrrlll part_rrrrlrrrllr

theorem part_rrrrlrrrlr : start.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7a71e3ad819ce8c3ce3b3879839e0e71d8f07380ef0f433ac7586c1f3361d9ad075cc3ccdc06eb437506d8e6c3b35875a35a0eb1d8758ecd6003ad36c83dc7871c87ac7598763ccc1d63ac1d9b0e740795ca0d69ad1c6b49b3345ad356a3635a9ad46c35a6b46c6d35a3609aad5355738d8a355aa8d5a9c2d96b4c9b32e7191b61ab564d99738c8da1ad35a8da35a6b51b411ad356a3635a4d699a2d5aa9b2d99386ab546ad4ce446d8d8d698d4b5a6d31ad31b3613556aa0
  decide +kernel

theorem part_rrrrlrrrl : start.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.r.r.r.r.l.r.r.r.l (by decide +kernel) part_rrrrlrrrll part_rrrrlrrrlr

theorem part_rrrrlrrrr : start.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7563b0ad9c69a5b36370f1c26d368d8da63664b56b46c6cd6a361ad3636c6c11b332d9b471b27291ab66c699383d25738cd99368d9ad46cda1b36366c16d8e36710d5a9ad46cd8dc3663671cc2dca6d61ce1ccd20f472f129b5a96b500
  decide +kernel

theorem part_rrrrlrrr : start.r.r.r.r.l.r.r.r.ok :=
  Work.join start.r.r.r.r.l.r.r.r (by decide +kernel) part_rrrrlrrrl part_rrrrlrrrr

theorem part_rrrrlrr : start.r.r.r.r.l.r.r.ok :=
  Work.join start.r.r.r.r.l.r.r (by decide +kernel) part_rrrrlrrl part_rrrrlrrr

theorem part_rrrrlr : start.r.r.r.r.l.r.ok :=
  Work.join start.r.r.r.r.l.r (by decide +kernel) part_rrrrlrl part_rrrrlrr

theorem part_rrrrl : start.r.r.r.r.l.ok :=
  Work.join start.r.r.r.r.l (by decide +kernel) part_rrrrll part_rrrrlr

theorem part_rrrrr : start.r.r.r.r.r.ok := by
  apply Work.checked _ 0x794e3b9568e347d51e1e380f8a3a939c7ccd0f3341f322753a88
  decide +kernel

theorem part_rrrr : start.r.r.r.r.ok :=
  Work.join start.r.r.r.r (by decide +kernel) part_rrrrl part_rrrrr

theorem part_rrr : start.r.r.r.ok :=
  Work.join start.r.r.r (by decide +kernel) part_rrrl part_rrrr

theorem part_rr : start.r.r.ok :=
  Work.join start.r.r (by decide +kernel) part_rrl part_rrr

theorem part_r : start.r.ok :=
  Work.join start.r (by decide +kernel) part_rl part_rr

theorem part_top : start.ok :=
  Work.join start (by decide +kernel) part_l part_r

theorem checked : verifyTree (mixNode 4) 120 (mixRoot 4) = true :=
  from_source 4 part_top (by decide)
